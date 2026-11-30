# patch_bot.py
import sys
from pathlib import Path

PATCH_MARKER = "# PATCHED_FOR_PERSISTENCE_V1"

PERSISTENCE_BLOCK = '''active_games = {}

# === PATCH: Games persistence across job restarts ===
GAMES_STATE_FILE = "active_games_state.json"
_STARTUP_DONE = False


def _serialize_game(game):
    return {
        "id": game.id,
        "start_msg_id": game.start_msg_id,
        "scenario_caption": game.scenario_caption,
        "builder": game.builder,
        "creator_guid": game.creator_guid,
        "should_forward": bool(game.should_forward),
        "start_time": game.start_time,
        "forwarded_msg_id": game.forwarded_msg_id,
        "timeout_warned": bool(game.timeout_warned),
        "closing": bool(game.closing),
        "started_at_ts": float(getattr(game, "started_at_ts", 0) or 0),
    }


def _save_games_state_sync():
    try:
        state = {}
        for chat_id, games in active_games.items():
            if not games:
                continue
            state[chat_id] = {gid: _serialize_game(g) for gid, g in games.items()}
        tmp = GAMES_STATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(state, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, GAMES_STATE_FILE)
    except Exception as error:
        log_error("save_games_state", error)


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
    if not os.path.exists(GAMES_STATE_FILE):
        return
    try:
        with open(GAMES_STATE_FILE, "r", encoding="utf-8") as f:
            state = json.load(f)
    except Exception as error:
        log_error("restore_games_state_read", error)
        return
    if not isinstance(state, dict):
        return
    now = time.time()
    try:
        loop = asyncio.get_running_loop()
    except RuntimeError:
        loop = None
    restored = 0
    expired = 0
    for chat_id, games_dict in state.items():
        if not isinstance(chat_id, str) or not chat_id.startswith("g"):
            continue
        if not isinstance(games_dict, dict):
            continue
        for gid, data in games_dict.items():
            if not isinstance(data, dict):
                continue
            try:
                started_at_ts = float(data.get("started_at_ts", 0) or 0)
                if started_at_ts <= 0:
                    started_at_ts = now
                elapsed = max(0.0, now - started_at_ts)
                start_time = data.get("start_time") or get_shamsi_now()
                game = Game(
                    id=data.get("id", gid),
                    start_msg_id=data.get("start_msg_id"),
                    scenario_caption=data.get("scenario_caption", ""),
                    builder=data.get("builder", ""),
                    creator_guid=data.get("creator_guid", ""),
                    should_forward=bool(data.get("should_forward")),
                    start_time=start_time,
                    start_mono=time.monotonic() - elapsed,
                )
                game.forwarded_msg_id = data.get("forwarded_msg_id")
                game.timeout_warned = bool(data.get("timeout_warned"))
                game.closing = bool(data.get("closing"))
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
                log_error("restore_one_game", error)
    logger.info("Games persistence: restored=%d expired_skipped=%d", restored, expired)
# === END PATCH ===
'''

PATCHES = [
    ("import threading\n",
     "import threading\nimport time\n",
     "Add time import"),

    ("active_games = {}\n",
     PERSISTENCE_BLOCK,
     "Add games persistence code"),

    ('        "timeout_warned", "closing", "warn_handle", "close_handle",\n    )',
     '        "timeout_warned", "closing", "warn_handle", "close_handle",\n        "started_at_ts",\n    )',
     "Add started_at_ts slot to Game"),

    ("        self.warn_handle = None\n        self.close_handle = None",
     "        self.warn_handle = None\n        self.close_handle = None\n        self.started_at_ts = time.time()",
     "Init started_at_ts in Game.__init__"),

    ('''    async def dispatch(self, update, normalized, is_admin, is_main_admin):
        if is_main_admin:
            for match_func, handler in self.routes_main:
                match = match_func(normalized)
                if match:
                    await handler(update, match)
                    return True
        if is_admin:
            for match_func, handler in self.routes_admin:
                match = match_func(normalized)
                if match:
                    await handler(update, match)
                    return True
        for match_func, handler in self.routes_all:
            match = match_func(normalized)
            if match:
                await handler(update, match)
                return True
        return False''',
     '''    async def dispatch(self, update, normalized, is_admin, is_main_admin):
        try:
            await _ensure_startup_once()
        except Exception as error:
            log_error("ensure_startup", error)
        try:
            if is_main_admin:
                for match_func, handler in self.routes_main:
                    match = match_func(normalized)
                    if match:
                        await handler(update, match)
                        return True
            if is_admin:
                for match_func, handler in self.routes_admin:
                    match = match_func(normalized)
                    if match:
                        await handler(update, match)
                        return True
            for match_func, handler in self.routes_all:
                match = match_func(normalized)
                if match:
                    await handler(update, match)
                    return True
            return False
        finally:
            try:
                _save_games_state_sync()
            except Exception:
                pass''',
     "Patch CommandRouter.dispatch"),

    ('''    async def dispatch(self, update, normalized):
        for match_func, handler in self.routes:
            match = match_func(normalized)
            if match:
                await handler(update, match)
                return True
        return False''',
     '''    async def dispatch(self, update, normalized):
        try:
            await _ensure_startup_once()
        except Exception as error:
            log_error("ensure_startup", error)
        try:
            for match_func, handler in self.routes:
                match = match_func(normalized)
                if match:
                    await handler(update, match)
                    return True
            return False
        finally:
            try:
                _save_games_state_sync()
            except Exception:
                pass''',
     "Patch PhotoRouter.dispatch"),
]


def find_source():
    for name in ("main.pyx", "main.py", "main(Copy).py"):
        p = Path(name)
        if p.exists():
            return p
    return None


def main():
    src = find_source()
    if src is None:
        print("❌ No source file found (main.pyx / main.py / main(Copy).py)")
        sys.exit(1)

    print(f"📄 Source: {src}")
    content = src.read_text(encoding="utf-8")

    if PATCH_MARKER in content:
        print("✅ Already patched. Nothing to do.")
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
