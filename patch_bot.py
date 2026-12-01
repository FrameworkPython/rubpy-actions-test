# patch_bot.py
import sys
from pathlib import Path

PATCH_MARKER = "# PATCHED_FOR_PERSISTENCE_V4"

PERSISTENCE_BLOCK = '''active_games = {}

# === PATCH: Games persistence in SQLite ===
import os
DATABASE_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "donito_bot.sqlite3")
logger.info(f"✅ PATCHED: DATABASE_PATH is now absolute -> {DATABASE_PATH}")
_STARTUP_DONE = False


def _serialize_game(game):
    return (
        game.id, game.start_msg_id, game.scenario_caption, game.builder,
        game.creator_guid, int(game.should_forward), game.start_time,
        float(getattr(game, "started_at_ts", 0) or 0), game.forwarded_msg_id,
        int(game.timeout_warned), int(game.closing)
    )


def _save_games_state_sync():
    import sqlite3
    try:
        conn = sqlite3.connect(DATABASE_PATH, timeout=10)
        cur = conn.cursor()
        cur.execute("DELETE FROM active_games_state")
        for chat_id, games in active_games.items():
            for gid, game in games.items():
                cur.execute(
                    "INSERT INTO active_games_state VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    (chat_id, *_serialize_game(game))
                )
        conn.commit()
        conn.close()
        logger.info(f"💾 Games state saved to DB (active: {sum(len(g) for g in active_games.values())})")
    except Exception as error:
        log_error("save_games_state_db", error)


async def _persistence_saver_loop():
    while True:
        await asyncio.sleep(20)
        _save_games_state_sync()


async def _ensure_startup_once():
    global _STARTUP_DONE
    if _STARTUP_DONE:
        return
    _STARTUP_DONE = True
    try:
        _restore_games_state()
    except Exception as error:
        log_error("startup_restore_games", error)
    spawn(_persistence_saver_loop())


def _restore_games_state():
    import sqlite3
    try:
        conn = sqlite3.connect(DATABASE_PATH, timeout=10)
        cur = conn.cursor()
        cur.execute("""CREATE TABLE IF NOT EXISTS active_games_state (
            chat_id TEXT, game_id TEXT, start_msg_id TEXT, scenario_caption TEXT,
            builder TEXT, creator_guid TEXT, should_forward INTEGER, start_time TEXT,
            started_at_ts REAL, forwarded_msg_id TEXT, timeout_warned INTEGER, closing INTEGER,
            PRIMARY KEY (chat_id, game_id))""")
        rows = cur.execute("SELECT * FROM active_games_state").fetchall()
        conn.close()
    except Exception as error:
        log_error("restore_games_state_db_read", error)
        return

    now = time.time()
    try:
        loop = asyncio.get_running_loop()
    except RuntimeError:
        loop = None
    restored = 0
    expired = 0

    for row in rows:
        try:
            (chat_id, gid, start_msg_id, scenario_caption, builder, creator_guid,
             should_forward, start_time, started_at_ts, forwarded_msg_id,
             timeout_warned, closing) = row

            if started_at_ts <= 0:
                started_at_ts = now
            elapsed = max(0.0, now - started_at_ts)
            
            game = Game(
                id=gid, start_msg_id=start_msg_id, scenario_caption=scenario_caption,
                builder=builder, creator_guid=creator_guid, should_forward=bool(should_forward),
                start_time=start_time, start_mono=time.monotonic() - elapsed,
            )
            game.forwarded_msg_id = forwarded_msg_id
            game.timeout_warned = bool(timeout_warned)
            game.closing = bool(closing)
            game.started_at_ts = started_at_ts

            if elapsed >= AUTO_CLOSE_AFTER_HOURS * 3600:
                expired += 1
                continue

            if loop is not None:
                if not game.timeout_warned and elapsed < WARNING_AFTER_HOURS * 3600:
                    remaining = WARNING_AFTER_HOURS * 3600 - elapsed
                    game.warn_handle = loop.call_later(remaining, _game_warning, chat_id, game.id)
                remaining_close = AUTO_CLOSE_AFTER_HOURS * 3600 - elapsed
                if remaining_close > 0:
                    game.close_handle = loop.call_later(remaining_close, _game_close, chat_id, game.id)

            active_games.setdefault(chat_id, {})[game.id] = game
            if game.start_msg_id is not None:
                start_message_index[(chat_id, game.start_msg_id)] = game.id
            restored += 1
        except Exception as error:
            log_error("restore_one_game_db", error)
            
    logger.info("Games DB persistence: restored=%d expired_skipped=%d", restored, expired)
# === END PATCH ===
'''

PATCHES = [
    ("import threading\n", "import threading\nimport time\n", "Add time import"),
    ("active_games = {}\n", PERSISTENCE_BLOCK, "Add DB games persistence code"),
    ('        "timeout_warned", "closing", "warn_handle", "close_handle",\n    )',
     '        "timeout_warned", "closing", "warn_handle", "close_handle",\n        "started_at_ts",\n    )',
     "Add started_at_ts slot"),
    ("        self.warn_handle = None\n        self.close_handle = None",
     "        self.warn_handle = None\n        self.close_handle = None\n        self.started_at_ts = time.time()",
     "Init started_at_ts"),
    ('''    async def dispatch(self, update, normalized, is_admin, is_main_admin):
        if is_main_admin:''',
     '''    async def dispatch(self, update, normalized, is_admin, is_main_admin):
        try: await _ensure_startup_once()
        except Exception: pass
        if is_main_admin:''',
     "Patch CommandRouter.dispatch (startup)"),
    ('''    async def dispatch(self, update, normalized):
        for match_func, handler in self.routes:''',
     '''    async def dispatch(self, update, normalized):
        try: await _ensure_startup_once()
        except Exception: pass
        for match_func, handler in self.routes:''',
     "Patch PhotoRouter.dispatch (startup)"),
    # لاگ گذاشتن برای زمان خواندن دیتابیس
    ('    meta = dict(cur.execute("SELECT key, value FROM meta").fetchall())',
     '    meta = dict(cur.execute("SELECT key, value FROM meta").fetchall())\n    logger.info(f"📂 DB LOADED from {DATABASE_PATH} | total_games in DB: {meta.get(\'total_games\', \'NOT_FOUND\')}")',
     "Log DB Load"),
    # اضافه کردن هندلر خروج
    ("        _DB_THREAD.start()\n",
     """        _DB_THREAD.start()
        import atexit
        def _flush_db_on_exit():
            try: _save_games_state_sync()
            except Exception: pass
            if _DB_QUEUE is not None:
                _DB_QUEUE.put(None)
                try: _DB_THREAD.join(timeout=5.0)
                except Exception: pass
        atexit.register(_flush_db_on_exit)
""",
     "Add DB queue flush on exit")
]

def main():
    src = next((Path(n) for n in ("main.pyx", "main.py") if Path(n).exists()), None)
    if not src:
        print("❌ No source file found.")
        sys.exit(1)

    content = src.read_text(encoding="utf-8")
    if PATCH_MARKER in content:
        print("✅ Already patched for DB persistence. Nothing to do.")
        return

    content = PATCH_MARKER + "\n" + content
    applied = 0
    for search, replace, desc in PATCHES:
        if search not in content:
            print(f"⚠️  Anchor not found for: {desc}")
            continue
        content = content.replace(search, replace, 1)
        applied += 1
        print(f"✅ {desc}")

    src.write_text(content, encoding="utf-8")
    print(f"\n🎉 Patched {applied} section(s) into {src}")

if __name__ == "__main__":
    main()
