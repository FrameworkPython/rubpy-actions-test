import asyncio
import heapq
import json
import logging
import os
import re
import signal
import sqlite3
import threading
import time
from collections import defaultdict
from datetime import datetime, timedelta
from operator import itemgetter
from queue import Empty, Queue
from functools import lru_cache
from zoneinfo import ZoneInfo

import httpx
import jdatetime
import uvloop
from rubpy import Client, filters

LOG_FORMAT = "%(asctime)s | %(levelname)-8s | %(name)s | %(message)s"
DATE_FORMAT = "%Y-%m-%d %H:%M:%S"
console_handler = logging.StreamHandler()
console_handler.setLevel(logging.INFO)
console_handler.setFormatter(logging.Formatter(LOG_FORMAT, datefmt=DATE_FORMAT))
logger = logging.getLogger("DonitoBot")
logger.setLevel(logging.INFO)
logger.addHandler(console_handler)
logger.propagate = False

TEHRAN_TZ = ZoneInfo("Asia/Tehran")

TARGET_GROUP_GUID = "g0DHpOn042b93c4982b5b135365c7bb6"
BROADCAST_GROUP_GUID = "g0EgTH60e7fac57047e1e8fd03e4ba77"
MAIN_ADMIN_GUID = "u0JNjam04cd438e3013ebd0111bc3fb3"
SUPER_ADMIN_GUIDS = set()
ADMIN_GUIDS = {MAIN_ADMIN_GUID}

GITHUB_GUID_URL = "https://raw.githubusercontent.com/FrameworkPython/BanerGozarGuid/main/README.md"
GITHUB_SYNC_HOUR = 23
GITHUB_SYNC_MINUTE = 59
GITHUB_FETCH_RETRIES = 4
GITHUB_FETCH_TIMEOUT = 15

IS_BOT_ACTIVE = True
WARNING_AFTER_HOURS = 5
AUTO_CLOSE_AFTER_HOURS = 6
FORWARD_RETRY_DELAY = 10
PENDING_FALLBACK_SECONDS = 20
PROCESSED_CACHE_LIMIT = 10000
FORWARD_WORKERS = 2
AUTO_DELETE_SECONDS = 15
BROADCAST_INTERVAL = 5
MAX_MENTIONS_PER_MSG = 30
TAG_CHUNK_LIMIT = 3800
TAG_SEND_INTERVAL = 2
USER_INFO_CONCURRENCY = 5
GROUP_FETCH_MAX_ITER = 500
GROUP_INFO_CONCURRENCY = 5

STORAGE_MODE = "database"
DATABASE_PATH = "data/donito_bot.sqlite3"
USE_DATABASE = STORAGE_MODE.strip().lower() in {"database", "db", "sqlite"}

SHUTDOWN_AFTER_MINUTES = int(os.getenv("SHUTDOWN_AFTER_MINUTES", "345"))
SHUTDOWN_HANDLE = None

CONFIRM_WORDS = frozenset({"بله", "آره", "اوکی", "تایید", "تائید", "باشه", "✅", "✓"})
REJECT_WORDS = frozenset({"نه", "خیر", "رد", "لغو", "❌", "✗"})
CONFIRM_OR_REJECT_WORDS = CONFIRM_WORDS | REJECT_WORDS
TOTAL_STATS_WORDS = frozenset({"کل", "کلی", "all", "total"})
ROLLBOOK_SUFFIX = "رول بوک"
SCENARIO_REMOVE_TERMS = ("دُنیتو", "دونیتو", "دنیتو", "رول‌بوک", "رول بوک", "رولبوک", "➪")
REPLY_DELETE_WORDS = frozenset({
    "حذف", "پاک",
    "حذف کن", "حذف کردن", "پاک کن", "پاک کردن",
})

NAME_MAP = {
    "فایتر": "Fighter", "اهورا": "Ahoora", "سبحان": "Geshtapo", "یحیی": "Yahya",
    "صبحان": "Geshtapo", "یکتا": "Yekta", "ساره": "Sareh", "مجی": "Moji",
    "گاد فادر": "GodFather", "گادفادر": "GodFather", "فرید": "Farid", "هانتر": "Hunter",
    "هانی": "Hani", "ماتادور": "Matador", "نیلوفر": "Niloofar", "هانیه": "Hanieh",
    "رضا": "Reza", "آتنا": "Atena", "اتنا": "Atena",
}
NAME_ID_MAP = {}
NEXT_BUILDER_ID = 1

FINGLISH_TABLE = str.maketrans({
    "ا": "a", "آ": "a", "ب": "b", "پ": "p", "ت": "t", "ث": "s", "ج": "j",
    "چ": "ch", "ح": "h", "خ": "kh", "د": "d", "ذ": "z", "ر": "r", "ز": "z",
    "ژ": "zh", "س": "s", "ش": "sh", "ص": "s", "ض": "z", "ط": "t", "ظ": "z",
    "ع": "a", "غ": "gh", "ف": "f", "ق": "gh", "ک": "k", "ك": "k", "گ": "g",
    "ل": "l", "م": "m", "ن": "n", "و": "oo", "ه": "h", "ی": "i", "ي": "i",
    "ئ": "e", "؟": "?", "،": ",", "؛": ";",
    "۰": "0", "۱": "1", "۲": "2", "۳": "3", "۴": "4",
    "۵": "5", "۶": "6", "۷": "7", "۸": "8", "۹": "9",
    "َ": "a", "ُ": "o", "ِ": "e", "\u200c": None,
})
NORMALIZE_TABLE = str.maketrans({8204: " ", 1610: "ی", 1603: "ک"})
DIGIT_TABLE = str.maketrans("۰۱۲۳۴۵۶۷۸۹", "0123456789")
_CLEAN_NAME_TABLE = str.maketrans({c: None for c in list(range(32)) + list(range(127, 160)) + [ord(c) for c in "[]<>"]})

NAME_BY_LEN = {}
_builder_lower_map = {}

def rebuild_name_index():
    global NAME_BY_LEN
    index = {}
    for name, mapped in NAME_MAP.items():
        index.setdefault(len(name), []).append((name, mapped))
    NAME_BY_LEN = index

def _rebuild_builder_lower_map():
    _builder_lower_map.clear()
    for k in game_stats["builder_stats"]:
        _builder_lower_map[k.lower()] = k
    for v in NAME_MAP.values():
        _builder_lower_map[v.lower()] = v

def get_pending_expire_seconds():
    if AUTO_DELETE_SECONDS is not None and AUTO_DELETE_SECONDS > 0:
        return AUTO_DELETE_SECONDS
    return PENDING_FALLBACK_SECONDS

rebuild_name_index()

START_REGEX = re.compile(r"^(?!پایان[\s,،])([^,،]+)[,،]\s*([^,،]+?)(?:\s*[,،]\s*(فور))?\s*$")
END_REGEX = re.compile(r"^پایان[\s,،]+(.+?)(?:\s*[,،]?\s*(فور))?\s*$")
LIST_GAMES_REGEX = re.compile(r"^(?:(?:لیست|نمایش)\s+)?بازی(?:\s+ها)?$")
DELETE_GAME_REGEX = re.compile(r"^(?:حذف|پاک)(?:\s+کردن)?\s+بازی\s+(\d+)$")
DELETE_ALL_REGEX = re.compile(r"^(?:حذف|پاک)(?:\s+کردن)?(?:\s+(?:تمام|همه|کل|کلیه|تمامی))?\s+بازی(?:\s+ها)?$")
AUTO_STATS_SET_REGEX = re.compile(r"^(?:آمار|احصائیه)\s+(?:خودکار|اتوماتیک)\s+(?:در\s+)?ساعت\s+(\d{1,2}:\d{2})$")
AUTO_STATS_DISABLE_REGEX = re.compile(r"^(?:لغو|حذف|غیرفعال|قطع)\s+(?:(?:آمار\s+(?:خودکار|اتوماتیک))|(?:(?:خودکار|اتوماتیک)\s+آمار))$")
SET_AUTO_DELETE_REGEX = re.compile(r"^(?:تنظیم|تنطیم)\s+(?:حذف\s+)?خودکار\s+(\d+)$")
DISABLE_AUTO_DELETE_REGEX = re.compile(r"^(?:لغو|حذف|غیرفعال|قطع)\s+(?:حذف\s+)?خودکار$")
CLOSE_GROUP_REGEX = re.compile(r"^(?:بستن|بسته|قفل)(?:\s+کردن)?(?:\s+(?:گروه|چت|گپ))?$")
OPEN_GROUP_REGEX = re.compile(r"^(?:باز\s+کردن|وا\s+کردن|آزاد\s+کردن)(?:\s+(?:گروه|چت|گپ))?$")
ADD_ADMIN_REGEX = re.compile(r"^(?:ادمین\s+کن|افزودن\s+ادمین|ادمین\s+کردن|ادمین\s+اضافه\s+کن)(?:\s+(\S+))?$")
REMOVE_ADMIN_REGEX = re.compile(r"^(?:عزل\s+ادمین|حذف\s+ادمین|برداشتن\s+ادمین|عزل\s+کردن)(?:\s+(\S+))?$")
DELETE_MESSAGES_REGEX = re.compile(r"^(?:حذف|پاک)(?:\s+کردن)?\s+پیام\s+(\d+)$")
BAN_REGEX = re.compile(r"^(?:بن(?:\s+کن)?|اخراج(?:\s+کن)?|حذف(?:\s+کن)?)(?:\s+(\S+))?$")
UNBAN_REGEX = re.compile(r"^(?:آنبن(?:\s+کن)?|لغو\s+بن|لغو\s+اخراج|برگردان|لغو\s+کردن|لغو)(?:\s+(\S+))?$")
BLOCK_REGEX = re.compile(r"^(?:بلاک|مسدود)(?:\s+کردن)?(?:\s+(\S+))?$")
UNBLOCK_REGEX = re.compile(r"^(?:آنبلاک|آن\s*بلاک|رفع(?:\s+کردن)?(?:\s+بلاک)|لغو(?:\s+کردن)?(?:\s+بلاک)|حذف(?:\s+کردن)?(?:\s+بلاک))(?:\s+(\S+))?$")
SPECIAL_REGEX = re.compile(r"^(?:ویژه|مخصوص|خاص)(?:\s+(\S+))?$")
OBJECT_ID_REGEX = re.compile(r"^[ugc]\w+$")
STATS_BASIC_REGEX = re.compile(r"^(?:آمار|stats|امار|احصائیه|وضعیت)(?!\s+اشتراک)(?:\s|$)")
STATS_TOTAL_REGEX = re.compile(r"^(?:آمار|stats|امار|احصائیه|وضعیت)\s+(?:کل|کلی|all|total)(?:\s|$)")
HELP_REGEX = re.compile(r"^(?:راهنما|help|کمک|راهنمایی|راهنمايي)(?:\s|$)")
STOP_REGEX = re.compile(r"^!stop$")
START_BOT_REGEX = re.compile(r"^!start$")
SET_BACKUP_TIME_REGEX = re.compile(r"^(?:تنظیم|تنطیم)\s+(?:زمان\s+)?بکاپ\s+ساعت\s+(\d{1,2}:\d{2})$")
ADD_SUB_REGEX = re.compile(r"^افزایش\s+اشتراک\s+(\d{4}[/-]\d{1,2}[/-]\d{1,2})$")
REDUCE_SUB_REGEX = re.compile(r"^کاهش\s+اشتراک\s+(\d{4}[/-]\d{1,2}[/-]\d{1,2})$")
SUB_STATUS_REGEX = re.compile(r"^وضعیت\s+اشتراک$")
CANCEL_SUB_REGEX = re.compile(r"^لغو\s+اشتراک$")
PV_LIST_GROUPS_REGEX = re.compile(r"^مدیریت\s+گروه(?:\s*ها)?$")
PV_ADD_GROUP_REGEX = re.compile(r"^افزودن\s+گروه\s+(.+)$", re.IGNORECASE | re.DOTALL)
PV_LEAVE_GROUP_REGEX = re.compile(r"^لفت\s+گروه\s+(\d+)$")
ADD_BUILDER_REGEX = re.compile(r"^(?:افزودن|اضافه\s+کردن|ثبت)\s+سازنده\s+(.+?)\s*=\s*(.+?)\s*$")
REMOVE_BUILDER_REGEX = re.compile(r"^(?:حذف|پاک)(?:\s+کردن)?\s+سازنده\s+(\d+)\s*$")
LIST_BUILDERS_REGEX = re.compile(r"^(?:(?:لیست|نمایش)\s+سازنده(?:\s+ها)?)$")
DELETE_BUILDER_STATS_REGEX = re.compile(r"^(?:حذف|پاک)(?:\s+کردن)?\s+آمار\s+سازنده\s+(\d+)\s*$")
MERGE_BUILDER_REGEX = re.compile(r"^ادغام\s+(?:سازنده\s+)?(\S+)\s+در\s+(\S+)\s*$")
DELETE_SCENARIO_STATS_REGEX = re.compile(r"^(?:حذف|پاک)(?:\s+کردن)?\s+آمار\s+سناریو\s+(\d+)\s*$")
MERGE_SCENARIO_REGEX = re.compile(r"^ادغام\s+سناریو\s+(.+?)\s+در\s+(.+?)\s*$")
ADD_SUPER_ADMIN_REGEX = re.compile(r"^(?:افزودن|اضافه\s+کردن|انتخاب)\s+جانشین(?:\s+(\S+))?$")
REMOVE_SUPER_ADMIN_REGEX = re.compile(r"^(?:حذف|پاک|عزل)(?:\s+کردن)?\s+جانشین(?:\s+(\S+))?$")
LIST_SUPER_ADMINS_REGEX = re.compile(r"^(?:(?:لیست|نمایش)\s+جانشین(?:\s+ها)?)$")
BROADCAST_ALL_REGEX = re.compile(r"^فور\s+همگانی\s*([\s\S]*)$")
CANCEL_BROADCAST_REGEX = re.compile(r"^(?:فور\s+لغو|لغو\s+فور|فورلغو|لغوفور)$")
TAG_ALL_REGEX = re.compile(r"^تگ(?:\s+کردن)?$")
PIN_REGEX = re.compile(r"^(?:(?:پین|سنجاق)(?:\s+کن|کردن)?|(?:پین|سنجاق)\s+بزن)$")
UNPIN_REGEX = re.compile(
    r"^(?:"
    r"(?:آن|ان)\s*(?:پین|پن)"
    r"|(?:آن|ان)پین"
    r"|(?:لغو|حذف|پاک|برداشتن|رفع|آزاد|ازاد|باز)\s*(?:کردن)?\s*(?:پین|پن)"
    r"|پین\s*(?:رو|را)?\s*(?:بردار|باز\s*کن|لغو\s*کن)"
    r")(?:\s+کن)?$"
)

_MENTION_RE = re.compile(r"\[([^\[\]]+?)\]\((u[0-9a-fA-F]+?)\)")
_MENTION_MARKER_RE = re.compile(r"\]\(u[0-9a-fA-F]+?\)")
_MD_NAME_CLEAN_RE = re.compile(r"[\[\]\(\)\n\r]")
TAG_SEPARATOR = " , "

HELP_TEXT = (
    "📖 راهنمای کامل ربات بنرگذار رول بوک\n\n"
    "🎮 شروع بازی (کاربران ویژه)\n"
    "• یک عکس با کپشن زیر بفرستید:\n"
    "  [سناریو] ، [سازنده] ، فور\n"
    "• «فور» اختیاری است (فوروارد به گروه رسمی).\n"
    "• پسوند « ➪ رول بوک» به‌صورت خودکار به همه سناریوها اضافه می‌شود.\n"
    "• مثال: مذاکره ، هانتر ، فور\n\n"
    "🆕 بنر با ریپلای (ادمین/ویژه)\n"
    "• یک عکس بدون کپشن ارسال کنید، سپس روی آن ریپلای بزنید و دستور را بفرستید:\n"
    "  مثال شروع: بازپرس ، فایتر ، فور\n"
    "  مثال پایان: پایان ، شهر ، فور\n"
    "• مدت اعتبار پیش‌نمایش از تنظیمات حذف خودکار پیروی می‌کند.\n"
    "• برای هر بازی فقط یک پیش‌نمایش با همان اطلاعات پذیرفته می‌شود.\n"
    "• هم فرستنده عکس و هم ریپلای‌زننده می‌توانند تأیید/رد کنند.\n\n"
    "✅ تأیید / ❌ رد بنر\n"
    "• بعد از ارسال عکس، پیش‌نمایشی دریافت می‌کنید.\n"
    "• با ریپلای روی پیش‌نمایش یکی از کلمات زیر را بفرستید:\n"
    "  تأیید: بله / آره / اوکی / تایید\n"
    "  رد: نه / خیر / رد / لغو\n\n"
    "🏁 پایان بازی\n"
    "• یک عکس با کپشن زیر بفرستید:\n"
    "  پایان [برنده] ، فور\n"
    "• یا با ریپلای روی عکس: پایان [برنده] ، فور\n\n"
    "📊 آمار و اطلاعات\n"
    "• آمار روزانه گروه: آمار / stats\n"
    "• آمار کلی گروه: آمار کل / آمار کلی\n"
    "• آمار اختصاصی: ریپلای روی کاربر + آمار\n"
    "• راهنما: راهنما / help\n"
    "• لیست بازی‌های فعال: لیست بازی‌ها\n"
    "• حذف یک بازی: حذف بازی 01\n"
    "• حذف تمام بازی‌ها: حذف تمام بازی‌ها\n\n"
    "💎 اشتراک (فقط سازنده اصلی)\n"
    "• افزایش اشتراک: افزایش اشتراک 1405/07/11\n"
    "• کاهش اشتراک: کاهش اشتراک 1405/07/11\n"
    "• وضعیت اشتراک: وضعیت اشتراک\n"
    "• لغو اشتراک: لغو اشتراک\n\n"
    "🧑‍💻 مدیریت سازنده‌ها (ادمین‌ها)\n"
    "• افزودن: افزودن سازنده فایتر = Fighter\n"
    "• حذف از لیست: حذف سازنده 1\n"
    "• نمایش لیست: لیست سازنده‌ها\n"
    "• حذف از آمار: حذف آمار سازنده 18\n"
    "• ادغام با نام: ادغام سازنده Mjtbi در Moji\n"
    "• ادغام با شماره: ادغام سازنده 18 در 4\n\n"
    "🎭 مدیریت سناریوها (ادمین‌ها)\n"
    "• حذف از آمار: حذف آمار سناریو 3\n"
    "• ادغام با نام: ادغام سناریو بازپرس در بازپرس ➪ رول بوک\n"
    "• ادغام با شماره: ادغام سناریو 2 در 1\n\n"
    "🏷 تگ کردن اعضا (ادمین اصلی و جانشین‌ها)\n"
    "• تگ کردن (بدون ریپلای): همه اعضا منشن می‌شوند\n"
    "• تگ کردن (با ریپلای): منشن‌ها روی همان پیام ارسال می‌شوند\n\n"
    "📌 پین و حذف پیام (ادمین‌ها)\n"
    "• حذف با ریپلای: ریپلای + «حذف» یا «پاک»\n"
    "• پین: ریپلای + «پین» یا «سنجاق»\n"
    "• برداشتن پین: ریپلای + «انپین» / «آنپین» / «لغو پین»\n\n"
    "📢 فور همگانی (ادمین اصلی و جانشین‌ها)\n"
    "• ارسال به همه اعضا: فور همگانی متن پیام\n"
    "• با ریپلای روی یک پیام: فور همگانی\n"
    "• لغو ارسال: فور لغو یا لغو فور\n\n"
    "👑 جانشین‌ها (فقط ادمین اصلی)\n"
    "• افزودن جانشین: افزودن جانشین / افزودن جانشین u0xxx\n"
    "• حذف جانشین: حذف جانشین / حذف جانشین u0xxx\n"
    "• لیست جانشین‌ها: لیست جانشین‌ها\n\n"
    "👑 دستورات مدیریت گروه (ادمین‌ها)\n"
    "• قفل گروه: قفل / قفل گروه / بستن\n"
    "• باز کردن گروه: بازکردن / باز کردن گروه / وا کردن\n\n"
    "🔨 مدیریت کاربران (ادمین‌ها)\n"
    "• ویژه کردن: ویژه / ویژه u0xxx\n"
    "• بلاک کردن: بلاک / بلاک u0xxx / مسدود\n"
    "• آنبلاک کردن: آنبلاک / رفع بلاک / آنبلاک u0xxx\n"
    "• بن کردن: بن / اخراج\n"
    "• آنبن + ارسال لینک: آنبن / برگردان / لغو بن\n\n"
    "⚙️ مدیریت ادمین‌ها (ادمین اصلی و جانشین‌ها)\n"
    "• افزودن ادمین: ادمین کن / افزودن ادمین u0xxx\n"
    "• حذف ادمین: عزل ادمین / حذف ادمین\n\n"
    "🧹 پاکسازی پیام‌ها (ادمین‌ها)\n"
    "• حذف پیام 20 (حداکثر ۱۰۰۰ پیام آخر)\n\n"
    "⏰ آمار خودکار (ادمین‌ها)\n"
    "• تنظیم: آمار خودکار ساعت 00:00\n"
    "• لغو: لغو آمار خودکار\n\n"
    "⏱️ حذف خودکار پیام‌ها (ادمین‌ها)\n"
    "• تنظیم: تنظیم حذف خودکار 15\n"
    "• لغو: لغو حذف خودکار\n"
    "• توجه: این تنظیم روی پیش‌نمایش بنر هم اعمال می‌شود\n\n"
    "📦 بکاپ خودکار (ادمین‌ها)\n"
    "• تنظیم زمان بکاپ: تنظیم بکاپ ساعت 23:59\n\n"
    "🛑 توقف و راه‌اندازی ربات (ادمین اصلی و جانشین‌ها)\n"
    "• توقف: !stop\n"
    "• راه‌اندازی: !start\n"
)

PV_HELP_TEXT = (
    "📖 راهنمای مدیریت ربات (پیوی سازنده اصلی)\n\n"
    "📋 مدیریت گروه‌ها\n"
    "• لیست گروه‌ها: مدیریت گروه ها\n"
    "• افزودن گروه: افزودن گروه <link>\n"
    "  مثال: افزودن گروه https://rubika.ir/joing/XXXX\n"
    "• لفت دادن گروه با شماره: لفت گروه 1\n\n"
    "💎 مدیریت اشتراک\n"
    "• برای تنظیم اشتراک، دستور را در خود گروه ارسال کنید:\n"
    "  افزایش اشتراک 1405/07/11\n"
    "  کاهش اشتراک 1405/07/11\n"
    "  لغو اشتراک\n"
    "  وضعیت اشتراک\n\n"
    "ℹ️ سایر دستورات مدیریتی در خود گروه‌ها اجرا می‌شوند."
)

active_games = {}
pending_banners = {}
pending_by_preview = {}
pending_ends = {}
pending_end_by_preview = {}
start_message_index = {}
processing_previews = set()
BACKGROUND_TASKS = set()
bot_groups = {}
group_subscriptions = {}
_last_group_display = []
_last_group_display_saved_at = ""

def _make_stats_dict():
    return {
        "total_games": 0,
        "daily_games": 0,
        "builder_stats": defaultdict(int),
        "scenario_stats": defaultdict(int),
        "daily_builder_stats": defaultdict(int),
        "daily_scenario_stats": defaultdict(int),
        "user_stats": {},
        "daily_user_stats": {},
        "last_reset": "",
    }

game_stats = _make_stats_dict()
group_game_stats = {}
BLOCKED_USERS = set()
SPECIAL_USERS = set()
AUTO_STATS_ENABLED = False
AUTO_STATS_TIME = None
AUTO_STATS_HANDLE = None
LAST_AUTO_STATS_DATE = ""
FORWARD_QUEUE = None
ACTIVE_EVENT = None
WORKERS = []
DB_CONNECTION = None
_DB_QUEUE = None
_DB_THREAD = None
BACKUP_TIME = "23:59"
_backup_task = None
_SELF_GUID = None
_active_broadcast = None
_github_sync_started = False

bot = Client("bot", sequential_handlers=True)

class RingBufferCache:
    __slots__ = ("_buffer", "_size", "_index", "_set")
    def __init__(self, size):
        self._buffer = [None] * size
        self._size = size
        self._index = 0
        self._set = set()
    def consume(self, item):
        if item in self._set:
            return False
        old = self._buffer[self._index]
        if old is not None:
            self._set.discard(old)
        self._buffer[self._index] = item
        self._set.add(item)
        self._index = (self._index + 1) % self._size
        return True

class Game:
    __slots__ = (
        "id", "start_msg_id", "scenario_caption", "builder", "creator_guid",
        "should_forward", "start_time", "start_ts", "forwarded_msg_id",
        "timeout_warned", "closing", "warn_handle", "close_handle",
    )
    def __init__(self, game_id, start_msg_id, scenario_caption, builder, creator_guid,
                 should_forward, start_time, start_ts):
        self.id = game_id
        self.start_msg_id = start_msg_id
        self.scenario_caption = scenario_caption
        self.builder = builder
        self.creator_guid = creator_guid
        self.should_forward = should_forward
        self.start_time = start_time
        self.start_ts = start_ts
        self.forwarded_msg_id = None
        self.timeout_warned = False
        self.closing = False
        self.warn_handle = None
        self.close_handle = None

class BannerData:
    __slots__ = (
        "chat_id", "file_inline", "download_task", "photo_raw", "caption", "file_meta",
        "should_forward", "scenario_caption", "builder_en", "now", "creator_guid",
        "builder_fa", "user_msg_id", "preview_msg_id", "expire_handle",
        "signature", "allowed_users", "command_msg_id",
    )
    def __init__(self, chat_id, file_inline, download_task, caption, file_meta,
                 should_forward, scenario_caption, builder_en, now, creator_guid, builder_fa, user_msg_id):
        self.chat_id = chat_id
        self.file_inline = file_inline
        self.download_task = download_task
        self.photo_raw = None
        self.caption = caption
        self.file_meta = file_meta
        self.should_forward = should_forward
        self.scenario_caption = scenario_caption
        self.builder_en = builder_en
        self.now = now
        self.creator_guid = creator_guid
        self.builder_fa = builder_fa
        self.user_msg_id = user_msg_id
        self.preview_msg_id = None
        self.expire_handle = None
        self.signature = None
        self.allowed_users = frozenset({creator_guid} if creator_guid else set())
        self.command_msg_id = None

class EndData:
    __slots__ = (
        "chat_id", "game_id", "file_inline", "download_task", "photo_raw", "caption",
        "file_meta", "should_forward", "winner", "now", "creator_guid", "user_msg_id",
        "preview_msg_id", "expire_handle",
        "signature", "allowed_users", "command_msg_id",
    )
    def __init__(self, chat_id, game_id, file_inline, download_task, caption, file_meta,
                 should_forward, winner, now, creator_guid, user_msg_id):
        self.chat_id = chat_id
        self.game_id = game_id
        self.file_inline = file_inline
        self.download_task = download_task
        self.photo_raw = None
        self.caption = caption
        self.file_meta = file_meta
        self.should_forward = should_forward
        self.winner = winner
        self.now = now
        self.creator_guid = creator_guid
        self.user_msg_id = user_msg_id
        self.preview_msg_id = None
        self.expire_handle = None
        self.signature = None
        self.allowed_users = frozenset({creator_guid} if creator_guid else set())
        self.command_msg_id = None

processed_message_ids = RingBufferCache(PROCESSED_CACHE_LIMIT)

class CommandRouter:
    __slots__ = ("routes_all", "routes_admin", "routes_main")
    def __init__(self):
        self.routes_all = []
        self.routes_admin = []
        self.routes_main = []
    def route(self, regex_pattern, handler, admin_only=False, main_admin_only=False):
        if main_admin_only:
            self.routes_main.append((regex_pattern.match, handler))
        elif admin_only:
            self.routes_admin.append((regex_pattern.match, handler))
        else:
            self.routes_all.append((regex_pattern.match, handler))
    async def dispatch(self, update, normalized, is_admin, is_main_admin):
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

class PhotoRouter:
    __slots__ = ("routes",)
    def __init__(self):
        self.routes = []
    def route(self, regex_pattern, handler):
        self.routes.append((regex_pattern.match, handler))
    async def dispatch(self, update, normalized):
        for match_func, handler in self.routes:
            match = match_func(normalized)
            if match:
                await handler(update, match)
                return True
        return False

text_router = CommandRouter()
photo_router = PhotoRouter()

def get_update_text(update):
    message = getattr(update, "message", None)
    if message is not None:
        return getattr(message, "text", None) or getattr(message, "caption", None) or ""
    return getattr(update, "text", None) or ""

def log_error(context, error):
    logger.error("%s | %s: %s", context, type(error).__name__, error)

def normalize_text(text):
    if not text:
        return ""
    return text.translate(NORMALIZE_TABLE).strip().lower()

def first_word(text):
    if not text:
        return ""
    part = text.partition(" ")[0]
    return part.strip(".,!?؟،؛:()")

def _task_done(task):
    BACKGROUND_TASKS.discard(task)
    if not task.cancelled():
        error = task.exception()
        if error is not None:
            logger.error("Background task error: %s", error)

def spawn(coro):
    task = asyncio.create_task(coro)
    BACKGROUND_TASKS.add(task)
    task.add_done_callback(_task_done)
    return task

def _silent_done(task):
    if not task.cancelled():
        task.exception()

def _utf16_len(text):
    return len(text.encode("utf-16-be")) // 2

def convert_markdown_mentions(text):
    if not _MENTION_MARKER_RE.search(text):
        return {"text": text}
    parts = []
    meta = []
    last_end = 0
    offset = 0
    for match in _MENTION_RE.finditer(text):
        start, end = match.span()
        display = match.group(1)
        guid = match.group(2)
        before = text[last_end:start]
        parts.append(before)
        offset += _utf16_len(before)
        display_len = _utf16_len(display)
        meta.append({
            "type": "MentionText",
            "from_index": offset,
            "length": display_len,
            "mention_text_object_guid": guid,
            "mention_text_user_id": guid,
            "mention_text_object_type": "User",
        })
        parts.append(display)
        offset += display_len
        last_end = end
    parts.append(text[last_end:])
    clean_text = "".join(parts)
    if meta:
        return {"text": clean_text, "metadata": {"meta_data_parts": meta}}
    return {"text": clean_text}

def _sanitize_md_name(name):
    clean = _MD_NAME_CLEAN_RE.sub("", name or "").strip()
    return clean or "کاربر"

def _clean_name_part(value):
    if not isinstance(value, str) or not value:
        return ""
    return value.translate(_CLEAN_NAME_TABLE).replace("\u200c", " ").replace("\ufeff", " ").strip()

def format_user_name(info):
    if not info:
        return "ناشناس"
    name = f"{info.get('first_name', '')} {info.get('last_name', '')}".strip()
    if not name:
        username = info.get("username", "")
        if username:
            name = f"@{username}"
    return name or "ناشناس"

async def fetch_user_info(user_guid):
    if not user_guid:
        return None
    info = {"first_name": "", "last_name": "", "username": ""}
    try:
        result = await bot.get_user_info(user_guid=user_guid)
        user = getattr(result, "user", None)
        if user is None and isinstance(result, dict):
            user = result.get("user")
        if user is not None:
            def _pick(obj, field):
                val = getattr(obj, field, None)
                if val is None and isinstance(obj, dict):
                    val = obj.get(field)
                return _clean_name_part(val)
            info = {
                "first_name": _pick(user, "first_name"),
                "last_name": _pick(user, "last_name"),
                "username": _pick(user, "username"),
            }
    except Exception as error:
        logger.warning("get_user_info failed for %s: %s", user_guid, error)
    return info

async def fetch_user_infos(guids, concurrency=USER_INFO_CONCURRENCY):
    unique = [g for g in set(guids) if g]
    if not unique:
        return {}
    sem = asyncio.Semaphore(concurrency)
    result = {}
    async def _one(g):
        async with sem:
            info = await fetch_user_info(g)
            if info is not None:
                result[g] = info
    await asyncio.gather(*[_one(g) for g in unique], return_exceptions=True)
    return result

async def _build_name_map(guids):
    infos = await fetch_user_infos(guids)
    return {g: format_user_name(info) for g, info in infos.items()}

async def delete_messages_safe(object_guid, message_ids):
    ids = [mid for mid in message_ids if mid is not None]
    if not ids:
        return
    try:
        await bot.delete_messages(object_guid=object_guid, message_ids=ids)
    except Exception as error:
        logger.warning("delete_messages failed: %s", error)

async def send_message_safe(object_guid, text, reply_to_message_id=None, auto_delete=None, metadata=None):
    payload = convert_markdown_mentions(text)
    kwargs = {"object_guid": object_guid, "text": payload["text"]}
    if "metadata" in payload:
        kwargs["metadata"] = payload["metadata"]
    elif metadata is not None:
        kwargs["metadata"] = metadata
    if reply_to_message_id is not None:
        kwargs["reply_to_message_id"] = reply_to_message_id
    if auto_delete is None:
        auto_delete = AUTO_DELETE_SECONDS
    if auto_delete is not None and auto_delete > 0:
        kwargs["auto_delete"] = auto_delete
    try:
        await bot.send_message(**kwargs)
    except Exception as error:
        logger.warning("send_message failed: %s", error)
        if "metadata" in kwargs:
            kwargs.pop("metadata", None)
        try:
            await bot.send_message(**kwargs)
        except Exception as error2:
            logger.warning("send_message fallback failed: %s", error2)

async def respond_and_cleanup(update, text, auto_delete=None):
    chat_guid = update.object_guid
    if auto_delete is None:
        auto_delete = AUTO_DELETE_SECONDS
    await send_message_safe(chat_guid, text, update.message_id, auto_delete)
    if chat_guid.startswith("g"):
        await delete_messages_safe(chat_guid, [update.message_id])

def get_shamsi_now():
    gnow = datetime.now(TEHRAN_TZ)
    jnow = jdatetime.datetime.fromgregorian(
        year=gnow.year, month=gnow.month, day=gnow.day,
        hour=gnow.hour, minute=gnow.minute, second=gnow.second,
    )
    return jnow.strftime("%Y/%m/%d - %H:%M")

def get_shamsi_date():
    gtoday = datetime.now(TEHRAN_TZ).date()
    jtoday = jdatetime.date.fromgregorian(date=gtoday)
    return jtoday.strftime("%Y/%m/%d")

def get_shamsi_today_obj():
    gtoday = datetime.now(TEHRAN_TZ).date()
    return jdatetime.date.fromgregorian(date=gtoday)

def persian_to_finglish(text):
    return text.translate(FINGLISH_TABLE).title().replace(" ", "")

def one_edit_match(a, b):
    len_a, len_b = len(a), len(b)
    if len_a == len_b:
        diff = 0
        for i in range(len_a):
            if a[i] != b[i]:
                diff += 1
                if diff > 1:
                    return False
        return True
    if len_a + 1 == len_b:
        a, b = b, a
        len_a, len_b = len_b, len_a
    elif len_b + 1 != len_a:
        return False
    ia = ib = diff = 0
    while ia < len_a and ib < len_b:
        if a[ia] != b[ib]:
            diff += 1
            if diff > 1:
                return False
            ia += 1
        else:
            ia += 1
            ib += 1
    return True

@lru_cache(maxsize=1024)
def normalize_builder_name_cached(raw):
    key = " ".join(raw.translate(NORMALIZE_TABLE).split())
    mapped = NAME_MAP.get(key)
    if mapped is not None:
        return mapped, None
    length = len(key)
    for candidates in (NAME_BY_LEN.get(length), NAME_BY_LEN.get(length - 1), NAME_BY_LEN.get(length + 1)):
        if not candidates:
            continue
        for name, mapped_name in candidates:
            if one_edit_match(key, name):
                return mapped_name, name
    return persian_to_finglish(key), None

def normalize_builder_name(raw):
    return normalize_builder_name_cached(raw)

def _build_scenario_caption(scenario_part):
    cleaned = scenario_part or ""
    for term in SCENARIO_REMOVE_TERMS:
        cleaned = cleaned.replace(term, " ")
    cleaned = " ".join(cleaned.split())
    if cleaned:
        return f"{cleaned} ➪ {ROLLBOOK_SUFFIX}"
    return ROLLBOOK_SUFFIX

def _canonicalize_builder_name(name):
    if not name or len(name) < 3:
        return name
    stats = game_stats["builder_stats"]
    if name in stats:
        return name
    low = name.lower()
    if low in _builder_lower_map:
        return _builder_lower_map[low]
    if len(name) >= 4:
        low_len = len(name)
        match = None
        count = 0
        for c in stats:
            if abs(len(c) - low_len) <= 1 and one_edit_match(low, c.lower()):
                match = c
                count += 1
                if count > 1:
                    break
        if count == 1:
            return match
        for c in NAME_MAP.values():
            if abs(len(c) - low_len) <= 1 and one_edit_match(low, c.lower()):
                match = c
                count += 1
                if count > 1:
                    break
        if count == 1:
            return match
    return name

def extract_message_id(result):
    if result is None:
        return None
    if isinstance(result, int):
        return result
    if isinstance(result, str):
        return int(result) if result.isdigit() else None
    if isinstance(result, (list, tuple)):
        return extract_message_id(result[0]) if result else None
    mid = getattr(result, "message_id", None)
    if mid is not None:
        return mid if isinstance(mid, int) else (int(mid) if isinstance(mid, str) and mid.isdigit() else None)
    mids = getattr(result, "message_ids", None)
    if mids:
        first = mids[0] if isinstance(mids, (list, tuple)) else mids
        return first if isinstance(first, int) else (int(first) if isinstance(first, str) and first.isdigit() else None)
    if isinstance(result, dict):
        mid = result.get("message_id")
        if mid is not None:
            return mid if isinstance(mid, int) else (int(mid) if isinstance(mid, str) and mid.isdigit() else None)
        mids = result.get("message_ids")
        if mids:
            first = mids[0] if isinstance(mids, (list, tuple)) else mids
            return first if isinstance(first, int) else (int(first) if isinstance(first, str) and first.isdigit() else None)
        mid = result.get("id")
        if mid is not None:
            return mid if isinstance(mid, int) else (int(mid) if isinstance(mid, str) and mid.isdigit() else None)
    return None

def extract_message_ids(result):
    if result is None:
        return []
    messages = getattr(result, "messages", None)
    if messages is None:
        if isinstance(result, dict):
            messages = result.get("messages")
        elif isinstance(result, list):
            messages = result
    if not messages:
        return []
    ids = []
    for message in messages:
        if isinstance(message, int):
            ids.append(message)
            continue
        if isinstance(message, dict):
            message_id = message.get("message_id")
        else:
            message_id = getattr(message, "message_id", None)
        if message_id:
            ids.append(message_id)
    return ids

def find_available_game_id(games):
    for index in range(1, 100):
        game_id = f"{index:02d}"
        if game_id not in games:
            return game_id
    return "XX"

def _is_protected_admin(guid):
    return guid == MAIN_ADMIN_GUID or guid in SUPER_ADMIN_GUIDS

def is_user_allowed(update):
    author = update.author_guid
    if author in ADMIN_GUIDS or author in SUPER_ADMIN_GUIDS:
        return True
    if not IS_BOT_ACTIVE or author in BLOCKED_USERS:
        return False
    return not SPECIAL_USERS or author in SPECIAL_USERS

def _format_scenario_line(items):
    if not items:
        return "📭 داده‌ای موجود نیست"
    return "\n".join(f"{index}. {name}: {count} بازی" for index, (name, count) in enumerate(items, 1))

def _format_user_ranking(users, unit, name_map):
    if not users:
        return "📭 داده‌ای موجود نیست"
    lines = []
    for index, (guid, count) in enumerate(users, 1):
        raw = name_map.get(guid) or "ناشناس"
        name = _sanitize_md_name(raw)
        lines.append(f"{index}. [{name}]({guid}) : {count} {unit}")
    return "\n".join(lines)

def _ensure_user_stats(container, user_guid):
    user = container.get(user_guid)
    if user is None:
        user = {"games": 0, "scenarios": defaultdict(int)}
        container[user_guid] = user
    return user

def _reset_stats_daily_memory(stats):
    stats["daily_games"] = 0
    stats["daily_builder_stats"].clear()
    stats["daily_scenario_stats"].clear()
    stats["daily_user_stats"].clear()

def _reset_daily_memory():
    _reset_stats_daily_memory(game_stats)
    for s in group_game_stats.values():
        _reset_stats_daily_memory(s)

def _increment_stats(stats, user_guids, builder, scenario):
    stats["total_games"] += 1
    stats["daily_games"] += 1
    if builder not in _builder_lower_map:
        _builder_lower_map[builder.lower()] = builder
    stats["builder_stats"][builder] += 1
    stats["daily_builder_stats"][builder] += 1
    stats["scenario_stats"][scenario] += 1
    stats["daily_scenario_stats"][scenario] += 1
    for user_guid in user_guids:
        user = _ensure_user_stats(stats["user_stats"], user_guid)
        user["games"] += 1
        user["scenarios"][scenario] += 1
        daily_user = _ensure_user_stats(stats["daily_user_stats"], user_guid)
        daily_user["games"] += 1
        daily_user["scenarios"][scenario] += 1

def _ensure_group_stats(group_guid):
    s = group_game_stats.get(group_guid)
    if s is None:
        s = _make_stats_dict()
        s["last_reset"] = get_shamsi_date()
        group_game_stats[group_guid] = s
    return s

def _db_create_tables():
    DB_CONNECTION.executescript("""
        CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS builder_stats (name TEXT PRIMARY KEY, count INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS scenario_stats (name TEXT PRIMARY KEY, count INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS daily_builder_stats (name TEXT PRIMARY KEY, count INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS daily_scenario_stats (name TEXT PRIMARY KEY, count INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS user_total (user_guid TEXT PRIMARY KEY, games INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS user_scenario (user_guid TEXT NOT NULL, scenario TEXT NOT NULL, count INTEGER NOT NULL, PRIMARY KEY (user_guid, scenario));
        CREATE TABLE IF NOT EXISTS daily_user_total (user_guid TEXT PRIMARY KEY, games INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS daily_user_scenario (user_guid TEXT NOT NULL, scenario TEXT NOT NULL, count INTEGER NOT NULL, PRIMARY KEY (user_guid, scenario));
        CREATE TABLE IF NOT EXISTS access_control (guid TEXT PRIMARY KEY, type TEXT NOT NULL CHECK(type IN ('admin', 'blocked', 'special')));
        CREATE TABLE IF NOT EXISTS builders (id INTEGER PRIMARY KEY AUTOINCREMENT, fa TEXT UNIQUE NOT NULL, en TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS super_admins (guid TEXT PRIMARY KEY);
        CREATE TABLE IF NOT EXISTS bot_groups (group_guid TEXT PRIMARY KEY, title TEXT, member_count INTEGER DEFAULT 0, subscription_end TEXT);
        CREATE TABLE IF NOT EXISTS group_builder_stats (group_guid TEXT, name TEXT, count INTEGER NOT NULL, PRIMARY KEY (group_guid, name));
        CREATE TABLE IF NOT EXISTS group_scenario_stats (group_guid TEXT, name TEXT, count INTEGER NOT NULL, PRIMARY KEY (group_guid, name));
        CREATE TABLE IF NOT EXISTS group_daily_builder_stats (group_guid TEXT, name TEXT, count INTEGER NOT NULL, PRIMARY KEY (group_guid, name));
        CREATE TABLE IF NOT EXISTS group_daily_scenario_stats (group_guid TEXT, name TEXT, count INTEGER NOT NULL, PRIMARY KEY (group_guid, name));
        CREATE TABLE IF NOT EXISTS group_user_total (group_guid TEXT, user_guid TEXT, games INTEGER NOT NULL, PRIMARY KEY (group_guid, user_guid));
        CREATE TABLE IF NOT EXISTS group_user_scenario (group_guid TEXT, user_guid TEXT, scenario TEXT, count INTEGER NOT NULL, PRIMARY KEY (group_guid, user_guid, scenario));
        CREATE TABLE IF NOT EXISTS group_daily_user_total (group_guid TEXT, user_guid TEXT, games INTEGER NOT NULL, PRIMARY KEY (group_guid, user_guid));
        CREATE TABLE IF NOT EXISTS group_daily_user_scenario (group_guid TEXT, user_guid TEXT, scenario TEXT, count INTEGER NOT NULL, PRIMARY KEY (group_guid, user_guid, scenario));
        CREATE TABLE IF NOT EXISTS group_meta (group_guid TEXT, key TEXT, value TEXT, PRIMARY KEY (group_guid, key));
        CREATE TABLE IF NOT EXISTS active_games (
            chat_id TEXT NOT NULL,
            game_id TEXT NOT NULL,
            start_msg_id INTEGER,
            scenario TEXT,
            builder TEXT,
            creator_guid TEXT,
            should_forward INTEGER,
            start_time TEXT,
            start_mono REAL,
            forwarded_msg_id INTEGER,
            PRIMARY KEY (chat_id, game_id)
        );
        CREATE TABLE IF NOT EXISTS pending_starts (
            chat_id TEXT NOT NULL,
            user_guid TEXT NOT NULL,
            file_inline TEXT,
            caption TEXT,
            file_meta TEXT,
            should_forward INTEGER,
            scenario TEXT,
            builder_en TEXT,
            now_str TEXT,
            creator_guid TEXT,
            builder_fa TEXT,
            user_msg_id INTEGER,
            preview_msg_id INTEGER,
            signature TEXT,
            allowed_users TEXT,
            command_msg_id INTEGER,
            PRIMARY KEY (chat_id, user_guid)
        );
        CREATE TABLE IF NOT EXISTS pending_ends (
            chat_id TEXT NOT NULL,
            user_guid TEXT NOT NULL,
            game_id TEXT,
            file_inline TEXT,
            caption TEXT,
            file_meta TEXT,
            should_forward INTEGER,
            winner TEXT,
            now_str TEXT,
            creator_guid TEXT,
            user_msg_id INTEGER,
            preview_msg_id INTEGER,
            signature TEXT,
            allowed_users TEXT,
            command_msg_id INTEGER,
            PRIMARY KEY (chat_id, user_guid)
        );
    """)

def _reset_daily_db():
    try:
        cur = DB_CONNECTION.cursor()
        cur.execute("DELETE FROM daily_builder_stats")
        cur.execute("DELETE FROM daily_scenario_stats")
        cur.execute("DELETE FROM daily_user_total")
        cur.execute("DELETE FROM daily_user_scenario")
        cur.execute("DELETE FROM group_daily_builder_stats")
        cur.execute("DELETE FROM group_daily_scenario_stats")
        cur.execute("DELETE FROM group_daily_user_total")
        cur.execute("DELETE FROM group_daily_user_scenario")
        cur.execute("UPDATE meta SET value='0' WHERE key='daily_games'")
        cur.execute("UPDATE group_meta SET value='0' WHERE key='daily_games'")
        cur.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_reset', ?)", (get_shamsi_date(),))
        DB_CONNECTION.commit()
    except Exception as error:
        log_error("reset_daily_db", error)

def _parse_game_start_ts(start_time_str, start_mono):
    try:
        v = float(start_mono) if start_mono is not None else 0
    except (TypeError, ValueError):
        v = 0
    if v > 1_000_000_000:
        return v
    try:
        jdt = jdatetime.datetime.strptime(start_time_str, "%Y/%m/%d - %H:%M")
        gt = jdt.togregorian()
        gt_aware = gt.replace(tzinfo=TEHRAN_TZ)
        ts = gt_aware.timestamp()
        if ts > 0:
            return ts
    except Exception:
        pass
    return time.time()

def _db_load():
    global NEXT_BUILDER_ID, MAIN_ADMIN_GUID, NAME_ID_MAP
    global AUTO_DELETE_SECONDS, AUTO_STATS_ENABLED, AUTO_STATS_TIME, BACKUP_TIME, IS_BOT_ACTIVE, LAST_AUTO_STATS_DATE
    cur = DB_CONNECTION.cursor()
    meta = dict(cur.execute("SELECT key, value FROM meta").fetchall())
    stats = game_stats
    stats["total_games"] = int(meta.get("total_games", 0))
    stats["daily_games"] = int(meta.get("daily_games", 0))
    stats["last_reset"] = meta.get("last_reset", "")
    for name, count in cur.execute("SELECT name, count FROM builder_stats"):
        stats["builder_stats"][name] = count
    for name, count in cur.execute("SELECT name, count FROM daily_builder_stats"):
        stats["daily_builder_stats"][name] = count
    for name, count in cur.execute("SELECT name, count FROM scenario_stats"):
        stats["scenario_stats"][name] = count
    for name, count in cur.execute("SELECT name, count FROM daily_scenario_stats"):
        stats["daily_scenario_stats"][name] = count
    for user_guid, games in cur.execute("SELECT user_guid, games FROM user_total"):
        user = _ensure_user_stats(stats["user_stats"], user_guid)
        if not user["games"]:
            user["games"] = games
    for user_guid, scenario, count in cur.execute("SELECT user_guid, scenario, count FROM user_scenario"):
        user = _ensure_user_stats(stats["user_stats"], user_guid)
        if not user["scenarios"][scenario]:
            user["scenarios"][scenario] = count
    for user_guid, games in cur.execute("SELECT user_guid, games FROM daily_user_total"):
        daily_user = _ensure_user_stats(stats["daily_user_stats"], user_guid)
        if not daily_user["games"]:
            daily_user["games"] = games
    for user_guid, scenario, count in cur.execute("SELECT user_guid, scenario, count FROM daily_user_scenario"):
        daily_user = _ensure_user_stats(stats["daily_user_stats"], user_guid)
        if not daily_user["scenarios"][scenario]:
            daily_user["scenarios"][scenario] = count
    for guid, acc_type in cur.execute("SELECT guid, type FROM access_control"):
        if acc_type == "admin":
            ADMIN_GUIDS.add(guid)
        elif acc_type == "blocked":
            BLOCKED_USERS.add(guid)
        elif acc_type == "special":
            SPECIAL_USERS.add(guid)
    try:
        for (guid,) in cur.execute("SELECT guid FROM super_admins"):
            SUPER_ADMIN_GUIDS.add(guid)
            ADMIN_GUIDS.add(guid)
    except Exception as error:
        logger.warning("load super_admins failed: %s", error)
    try:
        stored = meta.get("main_admin_guid")
        if stored:
            old = MAIN_ADMIN_GUID
            MAIN_ADMIN_GUID = stored
            ADMIN_GUIDS.add(stored)
            if old != stored:
                logger.info("Loaded MAIN_ADMIN_GUID from DB: %s", stored)
    except Exception as error:
        logger.warning("load main_admin_guid failed: %s", error)
    try:
        val = meta.get("auto_delete_seconds")
        if val is not None:
            if val == "none":
                AUTO_DELETE_SECONDS = None
            else:
                AUTO_DELETE_SECONDS = int(val)
        val = meta.get("auto_stats_enabled")
        if val is not None:
            AUTO_STATS_ENABLED = val == "1"
        val = meta.get("auto_stats_time")
        if val:
            AUTO_STATS_TIME = val
        val = meta.get("last_auto_stats_date")
        if val is not None:
            LAST_AUTO_STATS_DATE = val
        val = meta.get("backup_time")
        if val:
            BACKUP_TIME = val
        val = meta.get("is_bot_active")
        if val is not None:
            IS_BOT_ACTIVE = val == "1"
        logger.info("Loaded runtime settings: AUTO_DELETE=%s, AUTO_STATS_ENABLED=%s, AUTO_STATS_TIME=%s, LAST_AUTO_STATS_DATE=%s, BACKUP_TIME=%s, IS_BOT_ACTIVE=%s",
                    AUTO_DELETE_SECONDS, AUTO_STATS_ENABLED, AUTO_STATS_TIME, LAST_AUTO_STATS_DATE, BACKUP_TIME, IS_BOT_ACTIVE)
    except Exception as error:
        logger.warning("load runtime settings failed: %s", error)
    try:
        for guid, title, count, sub_end in cur.execute(
            "SELECT group_guid, title, member_count, subscription_end FROM bot_groups"
        ):
            bot_groups[guid] = {"title": title or "", "member_count": count or 0}
            if sub_end:
                parsed = _parse_shamsi_date(sub_end)
                if parsed:
                    group_subscriptions[guid] = parsed
    except Exception as error:
        logger.warning("load bot_groups failed: %s", error)
    try:
        for group_guid, name, count in cur.execute("SELECT group_guid, name, count FROM group_builder_stats"):
            _ensure_group_stats(group_guid)["builder_stats"][name] = count
        for group_guid, name, count in cur.execute("SELECT group_guid, name, count FROM group_scenario_stats"):
            _ensure_group_stats(group_guid)["scenario_stats"][name] = count
        for group_guid, name, count in cur.execute("SELECT group_guid, name, count FROM group_daily_builder_stats"):
            _ensure_group_stats(group_guid)["daily_builder_stats"][name] = count
        for group_guid, name, count in cur.execute("SELECT group_guid, name, count FROM group_daily_scenario_stats"):
            _ensure_group_stats(group_guid)["daily_scenario_stats"][name] = count
        for group_guid, ug, games in cur.execute("SELECT group_guid, user_guid, games FROM group_user_total"):
            _ensure_user_stats(_ensure_group_stats(group_guid)["user_stats"], ug)["games"] = games
        for group_guid, ug, sc, cnt in cur.execute("SELECT group_guid, user_guid, scenario, count FROM group_user_scenario"):
            _ensure_user_stats(_ensure_group_stats(group_guid)["user_stats"], ug)["scenarios"][sc] = cnt
        for group_guid, ug, games in cur.execute("SELECT group_guid, user_guid, games FROM group_daily_user_total"):
            _ensure_user_stats(_ensure_group_stats(group_guid)["daily_user_stats"], ug)["games"] = games
        for group_guid, ug, sc, cnt in cur.execute("SELECT group_guid, user_guid, scenario, count FROM group_daily_user_scenario"):
            _ensure_user_stats(_ensure_group_stats(group_guid)["daily_user_stats"], ug)["scenarios"][sc] = cnt
        for group_guid, key, value in cur.execute("SELECT group_guid, key, value FROM group_meta"):
            s = _ensure_group_stats(group_guid)
            if key == "total_games":
                s["total_games"] = int(value or 0)
            elif key == "daily_games":
                s["daily_games"] = int(value or 0)
            elif key == "last_reset":
                s["last_reset"] = value or ""
    except Exception as error:
        logger.warning("load group stats failed: %s", error)
    try:
        row = cur.execute("SELECT COUNT(*) FROM builders").fetchone()
        count = row[0] if row else 0
        if count == 0:
            for fa, en in NAME_MAP.items():
                cur.execute("INSERT INTO builders(fa, en) VALUES(?, ?)", (fa, en))
            DB_CONNECTION.commit()
            NAME_MAP.clear()
            NAME_ID_MAP.clear()
            NEXT_BUILDER_ID = 1
        for bid, fa, en in cur.execute("SELECT id, fa, en FROM builders ORDER BY id"):
            NAME_MAP[fa] = en
            NAME_ID_MAP[bid] = fa
            if bid >= NEXT_BUILDER_ID:
                NEXT_BUILDER_ID = bid + 1
        rebuild_name_index()
        _rebuild_builder_lower_map()
        normalize_builder_name_cached.cache_clear()
    except Exception as error:
        logger.warning("load builders failed: %s", error)
    try:
        for (chat_id, gid, smid, scen, build, cg, sf, st, sm, fmid) in cur.execute(
            "SELECT chat_id, game_id, start_msg_id, scenario, builder, creator_guid, "
            "should_forward, start_time, start_mono, forwarded_msg_id FROM active_games"
        ):
            start_ts = _parse_game_start_ts(st, sm)
            game = Game(gid, smid, scen, build, cg, bool(sf), st, start_ts)
            game.forwarded_msg_id = fmid
            active_games.setdefault(chat_id, {})[gid] = game
            if smid is not None:
                start_message_index[(chat_id, smid)] = gid
    except Exception as error:
        logger.warning("load active_games failed: %s", error)
    try:
        for row in cur.execute(
            "SELECT chat_id, user_guid, file_inline, caption, file_meta, should_forward, "
            "scenario, builder_en, now_str, creator_guid, builder_fa, user_msg_id, "
            "preview_msg_id, signature, allowed_users, command_msg_id FROM pending_starts"
        ):
            (chat_id, user_guid, file_inline, caption, file_meta_json, sf, scen,
             ben, now_str, cg, bfa, umid, pmid, sig, allowed_json, cmid) = row
            b = BannerData(chat_id, json.loads(file_inline), None, caption,
                           json.loads(file_meta_json or "{}"), bool(sf), scen, ben,
                           now_str, cg, bfa, umid)
            b.preview_msg_id = pmid
            b.signature = sig
            b.allowed_users = frozenset(json.loads(allowed_json or "[]"))
            b.command_msg_id = cmid
            pending_banners[(chat_id, user_guid)] = b
            if pmid:
                pending_by_preview[(chat_id, pmid)] = user_guid
    except Exception as error:
        logger.warning("load pending_starts failed: %s", error)
    try:
        for row in cur.execute(
            "SELECT chat_id, user_guid, game_id, file_inline, caption, file_meta, "
            "should_forward, winner, now_str, creator_guid, user_msg_id, "
            "preview_msg_id, signature, allowed_users, command_msg_id FROM pending_ends"
        ):
            (chat_id, user_guid, gid, file_inline, caption, file_meta_json, sf,
             winner, now_str, cg, umid, pmid, sig, allowed_json, cmid) = row
            e = EndData(chat_id, gid, json.loads(file_inline), None, caption,
                        json.loads(file_meta_json or "{}"), bool(sf), winner,
                        now_str, cg, umid)
            e.preview_msg_id = pmid
            e.signature = sig
            e.allowed_users = frozenset(json.loads(allowed_json or "[]"))
            e.command_msg_id = cmid
            pending_ends[(chat_id, user_guid)] = e
            if pmid:
                pending_end_by_preview[(chat_id, pmid)] = user_guid
    except Exception as error:
        logger.warning("load pending_ends failed: %s", error)

def _serialize_group_display():
    return [[guid, info.get("title", ""), info.get("member_count", 0)]
            for guid, info in _last_group_display]

def _persist_group_display():
    if not USE_DATABASE:
        return
    try:
        payload = json.dumps(_serialize_group_display(), ensure_ascii=False)
    except Exception as error:
        log_error("_persist_group_display_json", error)
        return
    _db_enqueue((18, payload, _last_group_display_saved_at))

def _restore_group_display():
    global _last_group_display, _last_group_display_saved_at
    if not USE_DATABASE or DB_CONNECTION is None:
        return
    try:
        cur = DB_CONNECTION.cursor()
        row = cur.execute("SELECT value FROM meta WHERE key='last_group_display'").fetchone()
        if not row or not row[0]:
            return
        data = json.loads(row[0])
        restored = []
        for item in data:
            if isinstance(item, (list, tuple)) and len(item) >= 3:
                guid, title, count = item[0], item[1], item[2]
                if isinstance(guid, str) and guid.startswith("g"):
                    try:
                        cnt = int(count or 0)
                    except Exception:
                        cnt = 0
                    restored.append((guid, {"title": title or "", "member_count": cnt}))
        _last_group_display = restored
        row2 = cur.execute("SELECT value FROM meta WHERE key='last_group_display_saved_at'").fetchone()
        if row2 and row2[0]:
            _last_group_display_saved_at = row2[0]
        logger.info("Restored %d groups from saved display", len(_last_group_display))
    except Exception as error:
        logger.warning("_restore_group_display failed: %s", error)

def _apply_stats_upsert(cur, guids, builder, scenario, prefix="", group_guid=None):
    if prefix == "":
        cur.execute("INSERT INTO meta(key, value) VALUES('total_games', 1) ON CONFLICT(key) DO UPDATE SET value = value + 1")
        cur.execute("INSERT INTO meta(key, value) VALUES('daily_games', 1) ON CONFLICT(key) DO UPDATE SET value = value + 1")
        cur.execute("INSERT INTO builder_stats(name, count) VALUES(?, 1) ON CONFLICT(name) DO UPDATE SET count = count + 1", (builder,))
        cur.execute("INSERT INTO scenario_stats(name, count) VALUES(?, 1) ON CONFLICT(name) DO UPDATE SET count = count + 1", (scenario,))
        cur.execute("INSERT INTO daily_builder_stats(name, count) VALUES(?, 1) ON CONFLICT(name) DO UPDATE SET count = count + 1", (builder,))
        cur.execute("INSERT INTO daily_scenario_stats(name, count) VALUES(?, 1) ON CONFLICT(name) DO UPDATE SET count = count + 1", (scenario,))
        for ug in guids:
            cur.execute("INSERT INTO user_total(user_guid, games) VALUES(?, 1) ON CONFLICT(user_guid) DO UPDATE SET games = games + 1", (ug,))
            cur.execute("INSERT INTO user_scenario(user_guid, scenario, count) VALUES(?, ?, 1) ON CONFLICT(user_guid, scenario) DO UPDATE SET count = count + 1", (ug, scenario))
            cur.execute("INSERT INTO daily_user_total(user_guid, games) VALUES(?, 1) ON CONFLICT(user_guid) DO UPDATE SET games = games + 1", (ug,))
            cur.execute("INSERT INTO daily_user_scenario(user_guid, scenario, count) VALUES(?, ?, 1) ON CONFLICT(user_guid, scenario) DO UPDATE SET count = count + 1", (ug, scenario))
    else:
        cur.execute("INSERT INTO group_meta(group_guid, key, value) VALUES(?, 'total_games', 1) ON CONFLICT(group_guid, key) DO UPDATE SET value = CAST(value AS INTEGER) + 1", (group_guid,))
        cur.execute("INSERT INTO group_meta(group_guid, key, value) VALUES(?, 'daily_games', 1) ON CONFLICT(group_guid, key) DO UPDATE SET value = CAST(value AS INTEGER) + 1", (group_guid,))
        cur.execute("INSERT INTO group_builder_stats(group_guid, name, count) VALUES(?, ?, 1) ON CONFLICT(group_guid, name) DO UPDATE SET count = count + 1", (group_guid, builder))
        cur.execute("INSERT INTO group_scenario_stats(group_guid, name, count) VALUES(?, ?, 1) ON CONFLICT(group_guid, name) DO UPDATE SET count = count + 1", (group_guid, scenario))
        cur.execute("INSERT INTO group_daily_builder_stats(group_guid, name, count) VALUES(?, ?, 1) ON CONFLICT(group_guid, name) DO UPDATE SET count = count + 1", (group_guid, builder))
        cur.execute("INSERT INTO group_daily_scenario_stats(group_guid, name, count) VALUES(?, ?, 1) ON CONFLICT(group_guid, name) DO UPDATE SET count = count + 1", (group_guid, scenario))
        for ug in guids:
            cur.execute("INSERT INTO group_user_total(group_guid, user_guid, games) VALUES(?, ?, 1) ON CONFLICT(group_guid, user_guid) DO UPDATE SET games = games + 1", (group_guid, ug))
            cur.execute("INSERT INTO group_user_scenario(group_guid, user_guid, scenario, count) VALUES(?, ?, ?, 1) ON CONFLICT(group_guid, user_guid, scenario) DO UPDATE SET count = count + 1", (group_guid, ug, scenario))
            cur.execute("INSERT INTO group_daily_user_total(group_guid, user_guid, games) VALUES(?, ?, 1) ON CONFLICT(group_guid, user_guid) DO UPDATE SET games = games + 1", (group_guid, ug))
            cur.execute("INSERT INTO group_daily_user_scenario(group_guid, user_guid, scenario, count) VALUES(?, ?, ?, 1) ON CONFLICT(group_guid, user_guid, scenario) DO UPDATE SET count = count + 1", (group_guid, ug, scenario))

def _db_apply(cur, item):
    if item[0] == 1:
        _, guid, acc_type, action = item
        if action == "add":
            cur.execute("INSERT OR REPLACE INTO access_control(guid, type) VALUES(?, ?)", (guid, acc_type))
        else:
            cur.execute("DELETE FROM access_control WHERE guid=? AND type=?", (guid, acc_type))
    elif item[0] == 2:
        _, today = item
        cur.execute("DELETE FROM daily_builder_stats")
        cur.execute("DELETE FROM daily_scenario_stats")
        cur.execute("DELETE FROM daily_user_total")
        cur.execute("DELETE FROM daily_user_scenario")
        cur.execute("DELETE FROM group_daily_builder_stats")
        cur.execute("DELETE FROM group_daily_scenario_stats")
        cur.execute("DELETE FROM group_daily_user_total")
        cur.execute("DELETE FROM group_daily_user_scenario")
        cur.execute("UPDATE meta SET value='0' WHERE key='daily_games'")
        cur.execute("UPDATE group_meta SET value='0' WHERE key='daily_games'")
        cur.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_reset', ?)", (today,))
    elif item[0] == 4:
        _, bid, fa, en = item
        cur.execute("INSERT OR REPLACE INTO builders(id, fa, en) VALUES(?, ?, ?)", (bid, fa, en))
    elif item[0] == 5:
        _, bid = item
        cur.execute("DELETE FROM builders WHERE id=?", (bid,))
    elif item[0] == 6:
        _, name = item
        cur.execute("DELETE FROM builder_stats WHERE name=?", (name,))
        cur.execute("DELETE FROM daily_builder_stats WHERE name=?", (name,))
        cur.execute("DELETE FROM group_builder_stats WHERE name=?", (name,))
        cur.execute("DELETE FROM group_daily_builder_stats WHERE name=?", (name,))
    elif item[0] == 7:
        _, src, dst, count, daily_count = item
        cur.execute("DELETE FROM builder_stats WHERE name=?", (src,))
        cur.execute("DELETE FROM daily_builder_stats WHERE name=?", (src,))
        if count:
            cur.execute("INSERT INTO builder_stats(name, count) VALUES(?, ?) ON CONFLICT(name) DO UPDATE SET count = count + ?", (dst, count, count))
        if daily_count:
            cur.execute("INSERT INTO daily_builder_stats(name, count) VALUES(?, ?) ON CONFLICT(name) DO UPDATE SET count = count + ?", (dst, daily_count, daily_count))
        cur.execute("DELETE FROM group_builder_stats WHERE name=?", (src,))
        cur.execute("DELETE FROM group_daily_builder_stats WHERE name=?", (src,))
        cur.execute("UPDATE OR IGNORE group_builder_stats SET name = ? WHERE name = ?", (dst, src))
        cur.execute("UPDATE OR IGNORE group_daily_builder_stats SET name = ? WHERE name = ?", (dst, src))
    elif item[0] == 8:
        _, name = item
        cur.execute("DELETE FROM scenario_stats WHERE name=?", (name,))
        cur.execute("DELETE FROM daily_scenario_stats WHERE name=?", (name,))
        cur.execute("DELETE FROM group_scenario_stats WHERE name=?", (name,))
        cur.execute("DELETE FROM group_daily_scenario_stats WHERE name=?", (name,))
    elif item[0] == 9:
        _, src, dst, count, daily_count = item
        cur.execute("DELETE FROM scenario_stats WHERE name=?", (src,))
        cur.execute("DELETE FROM daily_scenario_stats WHERE name=?", (src,))
        if count:
            cur.execute("INSERT INTO scenario_stats(name, count) VALUES(?, ?) ON CONFLICT(name) DO UPDATE SET count = count + ?", (dst, count, count))
        if daily_count:
            cur.execute("INSERT INTO daily_scenario_stats(name, count) VALUES(?, ?) ON CONFLICT(name) DO UPDATE SET count = count + ?", (dst, daily_count, daily_count))
        cur.execute("DELETE FROM group_scenario_stats WHERE name=?", (src,))
        cur.execute("DELETE FROM group_daily_scenario_stats WHERE name=?", (src,))
        cur.execute("UPDATE OR IGNORE group_scenario_stats SET name = ? WHERE name = ?", (dst, src))
        cur.execute("UPDATE OR IGNORE group_daily_scenario_stats SET name = ? WHERE name = ?", (dst, src))
    elif item[0] == 10:
        _, guid = item
        cur.execute("INSERT OR IGNORE INTO super_admins(guid) VALUES(?)", (guid,))
    elif item[0] == 11:
        _, guid = item
        cur.execute("DELETE FROM super_admins WHERE guid=?", (guid,))
    elif item[0] == 12:
        _, user_guids, builder, scenario, today, group_guid = item
        _apply_stats_upsert(cur, user_guids, builder, scenario, prefix="")
        if group_guid:
            _apply_stats_upsert(cur, user_guids, builder, scenario, prefix="group", group_guid=group_guid)
    elif item[0] == 13:
        _, new_guid = item
        cur.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('main_admin_guid', ?)", (new_guid,))
    elif item[0] == 14:
        _, group_guid, title, member_count = item
        cur.execute(
            "INSERT INTO bot_groups(group_guid, title, member_count) VALUES(?, ?, ?) "
            "ON CONFLICT(group_guid) DO UPDATE SET title = excluded.title, member_count = excluded.member_count",
            (group_guid, title, member_count),
        )
    elif item[0] == 15:
        _, group_guid = item
        cur.execute("DELETE FROM bot_groups WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_builder_stats WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_scenario_stats WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_daily_builder_stats WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_daily_scenario_stats WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_user_total WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_user_scenario WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_daily_user_total WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_daily_user_scenario WHERE group_guid=?", (group_guid,))
        cur.execute("DELETE FROM group_meta WHERE group_guid=?", (group_guid,))
    elif item[0] == 16:
        _, group_guid, end_date = item
        cur.execute(
            "INSERT INTO bot_groups(group_guid, subscription_end) VALUES(?, ?) "
            "ON CONFLICT(group_guid) DO UPDATE SET subscription_end = excluded.subscription_end",
            (group_guid, end_date)
        )
    elif item[0] == 17:
        _, group_guid = item
        cur.execute("UPDATE bot_groups SET subscription_end = NULL WHERE group_guid=?", (group_guid,))
    elif item[0] == 18:
        _, payload, saved_at = item
        cur.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_group_display', ?)", (payload,))
        cur.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_group_display_saved_at', ?)", (saved_at,))
    elif item[0] == 20:
        _, chat_id, gid, smid, scen, build, cg, sf, st, sm, fmid = item
        cur.execute(
            "INSERT OR REPLACE INTO active_games "
            "(chat_id, game_id, start_msg_id, scenario, builder, creator_guid, "
            "should_forward, start_time, start_mono, forwarded_msg_id) "
            "VALUES (?,?,?,?,?,?,?,?,?,?)",
            (chat_id, gid, smid, scen, build, cg, sf, st, sm, fmid),
        )
    elif item[0] == 21:
        _, chat_id, gid = item
        cur.execute("DELETE FROM active_games WHERE chat_id=? AND game_id=?", (chat_id, gid))
    elif item[0] == 22:
        _, chat_id = item
        cur.execute("DELETE FROM active_games WHERE chat_id=?", (chat_id,))
    elif item[0] == 23:
        _, chat_id, ug, fi, cap, fm, sf, scen, ben, nw, cg, bfa, umid, pmid, sig, au, cmid = item
        cur.execute(
            "INSERT OR REPLACE INTO pending_starts "
            "(chat_id, user_guid, file_inline, caption, file_meta, should_forward, "
            "scenario, builder_en, now_str, creator_guid, builder_fa, user_msg_id, "
            "preview_msg_id, signature, allowed_users, command_msg_id) "
            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (chat_id, ug, fi, cap, fm, sf, scen, ben, nw, cg, bfa, umid, pmid, sig, au, cmid),
        )
    elif item[0] == 24:
        _, chat_id, ug = item
        cur.execute("DELETE FROM pending_starts WHERE chat_id=? AND user_guid=?", (chat_id, ug))
    elif item[0] == 25:
        _, chat_id, ug, gid, fi, cap, fm, sf, w, nw, cg, umid, pmid, sig, au, cmid = item
        cur.execute(
            "INSERT OR REPLACE INTO pending_ends "
            "(chat_id, user_guid, game_id, file_inline, caption, file_meta, "
            "should_forward, winner, now_str, creator_guid, user_msg_id, "
            "preview_msg_id, signature, allowed_users, command_msg_id) "
            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (chat_id, ug, gid, fi, cap, fm, sf, w, nw, cg, umid, pmid, sig, au, cmid),
        )
    elif item[0] == 26:
        _, chat_id, ug = item
        cur.execute("DELETE FROM pending_ends WHERE chat_id=? AND user_guid=?", (chat_id, ug))
    elif item[0] == 30:
        _, key, value = item
        cur.execute("INSERT OR REPLACE INTO meta(key, value) VALUES(?, ?)", (key, value))

def _db_writer():
    q = _DB_QUEUE
    conn = DB_CONNECTION
    while True:
        item = q.get()
        if item is None:
            try:
                conn.commit()
            except Exception as error:
                log_error("db_writer_final_commit", error)
            return
        batch = [item]
        stop = False
        while True:
            try:
                nxt = q.get_nowait()
            except Empty:
                break
            if nxt is None:
                stop = True
                break
            batch.append(nxt)
        try:
            cur = conn.cursor()
            for it in batch:
                try:
                    cur.execute("SAVEPOINT sp_item")
                    _db_apply(cur, it)
                    cur.execute("RELEASE sp_item")
                except Exception as error:
                    try:
                        cur.execute("ROLLBACK TO sp_item")
                        cur.execute("RELEASE sp_item")
                    except Exception:
                        pass
                    log_error("db_writer_item", error)
            try:
                conn.commit()
            except Exception as error:
                try:
                    conn.rollback()
                except Exception:
                    pass
                log_error("db_writer_commit", error)
        except Exception as error:
            try:
                conn.rollback()
            except Exception:
                pass
            log_error("db_writer", error)
        if stop:
            return

def _db_enqueue(item):
    if USE_DATABASE and _DB_QUEUE is not None:
        _DB_QUEUE.put_nowait(item)

def _db_update_access(guid, acc_type, action):
    _db_enqueue((1, guid, acc_type, action))

def _db_save_active_game(game, chat_id):
    if not USE_DATABASE:
        return
    _db_enqueue((
        20, chat_id, game.id, game.start_msg_id, game.scenario_caption,
        game.builder, game.creator_guid, int(game.should_forward),
        game.start_time, game.start_ts, game.forwarded_msg_id,
    ))

def _db_delete_active_game(chat_id, game_id):
    _db_enqueue((21, chat_id, game_id))

def _db_delete_all_active_games(chat_id):
    _db_enqueue((22, chat_id))

def _db_save_pending_start(chat_id, user_guid, banner):
    if not USE_DATABASE:
        return
    try:
        fi = json.dumps(banner.file_inline, default=str)
        fm = json.dumps(banner.file_meta or {}, ensure_ascii=False)
        au = json.dumps(sorted(banner.allowed_users or []), ensure_ascii=False)
        _db_enqueue((
            23, chat_id, user_guid, fi, banner.caption, fm,
            int(banner.should_forward), banner.scenario_caption, banner.builder_en,
            banner.now, banner.creator_guid, banner.builder_fa, banner.user_msg_id,
            banner.preview_msg_id, banner.signature, au, banner.command_msg_id,
        ))
    except Exception as error:
        log_error("_db_save_pending_start", error)

def _db_delete_pending_start(chat_id, user_guid):
    _db_enqueue((24, chat_id, user_guid))

def _db_save_pending_end(chat_id, user_guid, end_data):
    if not USE_DATABASE:
        return
    try:
        fi = json.dumps(end_data.file_inline, default=str)
        fm = json.dumps(end_data.file_meta or {}, ensure_ascii=False)
        au = json.dumps(sorted(end_data.allowed_users or []), ensure_ascii=False)
        _db_enqueue((
            25, chat_id, user_guid, end_data.game_id, fi, end_data.caption, fm,
            int(end_data.should_forward), end_data.winner, end_data.now,
            end_data.creator_guid, end_data.user_msg_id, end_data.preview_msg_id,
            end_data.signature, au, end_data.command_msg_id,
        ))
    except Exception as error:
        log_error("_db_save_pending_end", error)

def _db_delete_pending_end(chat_id, user_guid):
    _db_enqueue((26, chat_id, user_guid))

def _reschedule_game_timers():
    loop = asyncio.get_running_loop()
    now_ts = time.time()
    for chat_id, games in list(active_games.items()):
        for game in list(games.values()):
            elapsed = now_ts - game.start_ts
            warn_delay = WARNING_AFTER_HOURS * 3600 - elapsed
            close_delay = AUTO_CLOSE_AFTER_HOURS * 3600 - elapsed
            if close_delay <= 0:
                spawn(close_expired_game(chat_id, game))
                continue
            if not game.timeout_warned:
                if warn_delay <= 0:
                    game.timeout_warned = True
                    spawn(send_game_timeout_warning(chat_id, game, WARNING_AFTER_HOURS))
                else:
                    game.warn_handle = loop.call_later(warn_delay, _game_warning, chat_id, game.id)
            if close_delay > 0:
                game.close_handle = loop.call_later(close_delay, _game_close, chat_id, game.id)

def _reschedule_pending_expiry():
    loop = asyncio.get_running_loop()
    expire_seconds = get_pending_expire_seconds()
    for (chat_id, user_guid), b in list(pending_banners.items()):
        if b.preview_msg_id:
            b.expire_handle = loop.call_later(
                expire_seconds, expire_pending, chat_id, user_guid, b.preview_msg_id
            )
    for (chat_id, user_guid), e in list(pending_ends.items()):
        if e.preview_msg_id:
            e.expire_handle = loop.call_later(
                expire_seconds, expire_pending_end, chat_id, user_guid, e.preview_msg_id
            )

def _init_storage():
    global DB_CONNECTION, USE_DATABASE, _DB_QUEUE, _DB_THREAD, NEXT_BUILDER_ID
    if not USE_DATABASE:
        NAME_ID_MAP.clear()
        NEXT_BUILDER_ID = 1
        for fa in NAME_MAP.keys():
            NAME_ID_MAP[NEXT_BUILDER_ID] = fa
            NEXT_BUILDER_ID += 1
        _rebuild_builder_lower_map()
        logger.info("حالت ذخیره‌سازی: memory (همه چیز فقط در حافظه)")
        return
    try:
        os.makedirs(os.path.dirname(DATABASE_PATH) or ".", exist_ok=True)
        DB_CONNECTION = sqlite3.connect(DATABASE_PATH, check_same_thread=False)
        DB_CONNECTION.execute("PRAGMA journal_mode=WAL")
        DB_CONNECTION.execute("PRAGMA synchronous=NORMAL")
        DB_CONNECTION.execute("PRAGMA temp_store=MEMORY")
        DB_CONNECTION.execute("PRAGMA cache_size=-4000")
        DB_CONNECTION.execute("PRAGMA busy_timeout=5000")
        _db_create_tables()
        _db_load()
        _restore_group_display()
        _DB_QUEUE = Queue()
        _DB_THREAD = threading.Thread(target=_db_writer, daemon=True)
        _DB_THREAD.start()
        _ensure_daily_reset()
        logger.info("حالت ذخیره‌سازی: database (همه چیز در دیتابیس)")
    except Exception as error:
        DB_CONNECTION = None
        USE_DATABASE = False
        log_error("storage_init", error)

def _ensure_daily_reset():
    today = get_shamsi_date()
    if game_stats["last_reset"] != today:
        logger.info("Resetting daily stats, old: %s, new: %s", game_stats["last_reset"], today)
        _reset_daily_memory()
        game_stats["last_reset"] = today
        for s in group_game_stats.values():
            s["last_reset"] = today
        if USE_DATABASE:
            _db_enqueue((2, today))

def update_stats(builder, scenario, user_guid, group_guid=None):
    update_stats_multi(builder, scenario, [user_guid], group_guid=group_guid)

def update_stats_multi(builder, scenario, user_guids, group_guid=None):
    _ensure_daily_reset()
    builder = _canonicalize_builder_name(builder)
    clean_guids = []
    seen = set()
    for g in user_guids:
        if not g:
            continue
        if g in seen:
            continue
        seen.add(g)
        clean_guids.append(g)
    if not clean_guids:
        return
    _increment_stats(game_stats, clean_guids, builder, scenario)
    if group_guid:
        gs = _ensure_group_stats(group_guid)
        _increment_stats(gs, clean_guids, builder, scenario)
        if not gs["last_reset"]:
            gs["last_reset"] = get_shamsi_date()
    if USE_DATABASE:
        _db_enqueue((12, tuple(clean_guids), builder, scenario, get_shamsi_date(), group_guid))

def _sorted_builder_ranking(stats=None):
    s = stats if stats is not None else game_stats
    return [name for name, _ in sorted(s["builder_stats"].items(), key=itemgetter(1), reverse=True)]

def _sorted_scenario_ranking(stats=None):
    s = stats if stats is not None else game_stats
    return [name for name, _ in sorted(s["scenario_stats"].items(), key=itemgetter(1), reverse=True)]

async def _generate_stats_text(stats, title, daily_date, today, include_total=False):
    total_games = stats["total_games"]
    total_builders = sorted(stats["builder_stats"].items(), key=itemgetter(1), reverse=True)
    total_scenarios = sorted(stats["scenario_stats"].items(), key=itemgetter(1), reverse=True)
    total_users_raw = sorted(
        ((guid, data.get("games", 0)) for guid, data in stats["user_stats"].items()),
        key=itemgetter(1),
        reverse=True,
    )
    daily_games = stats["daily_games"]
    daily_builders = sorted(stats["daily_builder_stats"].items(), key=itemgetter(1), reverse=True)
    daily_scenarios = sorted(stats["daily_scenario_stats"].items(), key=itemgetter(1), reverse=True)
    daily_users_raw = sorted(
        ((guid, data.get("games", 0)) for guid, data in stats["daily_user_stats"].items()),
        key=itemgetter(1),
        reverse=True,
    )
    all_guids = list({g for g, _ in total_users_raw} | {g for g, _ in daily_users_raw})
    name_map = await _build_name_map(all_guids)
    daily_builder_lines = _format_scenario_line(daily_builders)
    daily_scenario_lines = _format_scenario_line(daily_scenarios)
    daily_user_lines = _format_user_ranking(daily_users_raw, "بنر", name_map)
    daily_section = (
        f"📊 آمار روزانه {title}\n\n"
        f"📅 تاریخ آمار: {daily_date}\n"
        f"📈 بازی‌های ثبت‌شده: {daily_games}\n\n"
        f"🥇 سازنده‌های روزانه:\n{daily_builder_lines}\n\n"
        f"🎭 سناریوهای روزانه:\n{daily_scenario_lines}\n\n"
        f"🏅 بنرگذاران روزانه:\n{daily_user_lines}"
    )
    if not include_total:
        return daily_section
    total_builder_lines = _format_scenario_line(total_builders)
    total_scenario_lines = _format_scenario_line(total_scenarios)
    total_user_lines = _format_user_ranking(total_users_raw, "بنر", name_map)
    total_section = (
        f"📊 آمار کلی {title}\n\n"
        f"📅 تاریخ: {today}\n"
        f"🎮 کل بازی‌های برگزار شده: {total_games}\n\n"
        f"🥇 سازنده‌ها (کل):\n{total_builder_lines}\n\n"
        f"🎭 سناریوها (کل):\n{total_scenario_lines}\n\n"
        f"🏅 بنرگذاران (کل):\n{total_user_lines}"
    )
    return f"{total_section}\n\n➖➖➖➖➖➖➖➖\n\n{daily_section}"

async def generate_daily_stats_text(group_guid=None):
    _ensure_daily_reset()
    if group_guid:
        stats = _ensure_group_stats(group_guid)
        title = "گروه"
    else:
        stats = game_stats
        title = "ربات رول بوک"
    stats_date = stats["last_reset"] or get_shamsi_date()
    return await _generate_stats_text(stats, title, stats_date, get_shamsi_date(), include_total=False)

async def generate_total_stats_text(group_guid=None):
    _ensure_daily_reset()
    if group_guid:
        stats = _ensure_group_stats(group_guid)
        title = "گروه"
    else:
        stats = game_stats
        title = "ربات رول بوک"
    stats_date = stats["last_reset"] or get_shamsi_date()
    return await _generate_stats_text(stats, title, stats_date, get_shamsi_date(), include_total=True)

async def generate_user_stats_text(user_guid, group_guid=None):
    _ensure_daily_reset()
    user_guid = (user_guid or "").strip()
    stats = _ensure_group_stats(group_guid) if group_guid else game_stats
    stats_date = stats["last_reset"] or get_shamsi_date()
    display = "ناشناس"
    if user_guid:
        info = await fetch_user_info(user_guid)
        display = format_user_name(info)
    display = _sanitize_md_name(display)
    user = stats["user_stats"].get(user_guid)
    daily_user = stats["daily_user_stats"].get(user_guid)
    total_games = user["games"] if user else 0
    daily_games = daily_user["games"] if daily_user else 0
    total_top = heapq.nlargest(3, user["scenarios"].items() if user else [], key=itemgetter(1))
    daily_top = heapq.nlargest(3, daily_user["scenarios"].items() if daily_user else [], key=itemgetter(1))
    total_lines = _format_scenario_line(total_top)
    daily_lines = _format_scenario_line(daily_top)
    user_tag = f"[{display}]({user_guid})" if user_guid else "ناشناس"
    scope = "گروه" if group_guid else "ربات"
    return (
        f"👤 آمار اختصاصی کاربر ({scope})\n\n"
        f"🆔 کاربر: {user_tag}\n"
        f"🔑 شناسه: `{user_guid}`\n"
        f"📅 تاریخ آمار روزانه: {stats_date}\n\n"
        f"🎮 کل بازی‌ها: {total_games}\n"
        f"📈 بازی‌های روز: {daily_games}\n\n"
        f"🏆 سناریوهای برتر (کل):\n{total_lines}\n\n"
        f"📅 سناریوهای برتر (روز):\n{daily_lines}"
    )

def set_bot_active(value):
    global IS_BOT_ACTIVE
    IS_BOT_ACTIVE = value
    _db_enqueue((30, "is_bot_active", "1" if value else "0"))
    if ACTIVE_EVENT is not None:
        if value:
            ACTIVE_EVENT.set()
        else:
            ACTIVE_EVENT.clear()

def _parse_shamsi_date(value):
    if not value:
        return None
    cleaned = value.replace("-", "/").strip()
    try:
        dt = jdatetime.datetime.strptime(cleaned, "%Y/%m/%d")
        return dt.date()
    except Exception:
        return None

def set_group_subscription(group_guid, end_date_str):
    end_date = _parse_shamsi_date(end_date_str)
    if end_date is None:
        return None
    normalized = end_date.strftime("%Y/%m/%d")
    group_subscriptions[group_guid] = end_date
    if USE_DATABASE:
        _db_enqueue((16, group_guid, normalized))
    return normalized

def clear_group_subscription(group_guid):
    group_subscriptions.pop(group_guid, None)
    if USE_DATABASE:
        _db_enqueue((17, group_guid))

def is_group_subscribed(group_guid):
    end_date = group_subscriptions.get(group_guid)
    if not end_date:
        return False
    return get_shamsi_today_obj() <= end_date

def days_remaining_subscription(group_guid):
    end_date = group_subscriptions.get(group_guid)
    if not end_date:
        return None
    return (end_date - get_shamsi_today_obj()).days

def _update_main_admin(new_guid):
    global MAIN_ADMIN_GUID
    if not new_guid or new_guid == MAIN_ADMIN_GUID:
        return False
    old_guid = MAIN_ADMIN_GUID
    MAIN_ADMIN_GUID = new_guid
    ADMIN_GUIDS.add(new_guid)
    if USE_DATABASE:
        _db_enqueue((13, new_guid))
    logger.info("MAIN_ADMIN_GUID updated: %s -> %s", old_guid, new_guid)
    return True

async def _fetch_main_admin_guid_from_github():
    last_error = None
    for attempt in range(1, GITHUB_FETCH_RETRIES + 1):
        try:
            async with httpx.AsyncClient(timeout=GITHUB_FETCH_TIMEOUT) as client:
                response = await client.get(GITHUB_GUID_URL)
                response.raise_for_status()
                text = (response.text or "").strip()
                if not text:
                    raise ValueError("empty response")
                m = re.search(r"u[0-9A-Za-z]{10,}", text)
                if not m:
                    raise ValueError(f"no guid in response: {text[:80]}")
                return m.group(0)
        except Exception as error:
            last_error = error
            logger.warning("GitHub guid fetch attempt %d/%d failed: %s",
                           attempt, GITHUB_FETCH_RETRIES, error)
            if attempt < GITHUB_FETCH_RETRIES:
                await asyncio.sleep(2 ** attempt)
    if last_error is not None:
        log_error("github_guid_fetch", last_error)
    return None

async def _github_sync_loop():
    while True:
        try:
            now = datetime.now(TEHRAN_TZ)
            target = now.replace(hour=GITHUB_SYNC_HOUR, minute=GITHUB_SYNC_MINUTE, second=0, microsecond=0)
            if target <= now:
                target += timedelta(days=1)
            delay = (target - now).total_seconds()
            logger.info("⏰ GitHub guid sync next: %s (%.0f sec)", target, delay)
            await asyncio.sleep(delay)
            fetched = await _fetch_main_admin_guid_from_github()
            if not fetched:
                continue
            if fetched == MAIN_ADMIN_GUID:
                logger.info("GitHub guid sync: no change (%s)", fetched)
                continue
            _update_main_admin(fetched)
        except asyncio.CancelledError:
            return
        except Exception as error:
            log_error("github_sync_loop", error)
            await asyncio.sleep(60)

def start_github_sync_task():
    global _github_sync_started
    if _github_sync_started:
        return
    _github_sync_started = True
    spawn(_github_sync_loop())

async def forward_worker():
    queue = FORWARD_QUEUE
    event = ACTIVE_EVENT
    target = TARGET_GROUP_GUID
    forward_messages = bot.forward_messages
    while True:
        task = await queue.get()
        try:
            if not IS_BOT_ACTIVE:
                await event.wait()
            try:
                result = await asyncio.wait_for(
                    forward_messages(
                        from_object_guid=task["from_guid"],
                        message_ids=[task["message_id"]],
                        to_object_guid=target,
                    ),
                    timeout=30,
                )
                forwarded = extract_message_id(result)
                chat_id = task.get("chat_id")
                game_id = task.get("game_id")
                if chat_id and game_id and forwarded is not None:
                    games = active_games.get(chat_id)
                    if games:
                        game = games.get(game_id)
                        if game is not None:
                            game.forwarded_msg_id = forwarded
                            _db_save_active_game(game, chat_id)
            except Exception as error:
                log_error("forward_queue", error)
                retries = task.get("retries", 0) + 1
                if retries < 3:
                    task["retries"] = retries
                    asyncio.get_running_loop().call_later(FORWARD_RETRY_DELAY, queue.put_nowait, task)
        finally:
            queue.task_done()

def get_forward_queue():
    global FORWARD_QUEUE, ACTIVE_EVENT
    if FORWARD_QUEUE is None:
        FORWARD_QUEUE = asyncio.Queue()
        ACTIVE_EVENT = asyncio.Event()
        if IS_BOT_ACTIVE:
            ACTIVE_EVENT.set()
        for _ in range(FORWARD_WORKERS):
            WORKERS.append(asyncio.create_task(forward_worker()))
    return FORWARD_QUEUE

def cancel_game_timers(game):
    for key in ("warn_handle", "close_handle"):
        handle = getattr(game, key, None)
        if handle is not None:
            handle.cancel()
            setattr(game, key, None)

async def send_game_timeout_warning(chat_id, game, hours):
    text = (
        f"⚠️ هشدار زمان بازی\n\n"
        f"بازی شماره `{game.id}`\n"
        f"سناریو: {game.scenario_caption}\n"
        f"مدت زمان: {hours:.1f} ساعت\n\n"
        f"لطفاً نسبت به پایان بازی اقدام کنید."
    )
    await send_message_safe(chat_id, text, game.start_msg_id)

async def close_expired_game(chat_id, game):
    games = active_games.get(chat_id)
    if not games:
        return
    removed = games.pop(game.id, None)
    if removed is None:
        return
    cancel_game_timers(removed)
    if not games:
        active_games.pop(chat_id, None)
    start_message_index.pop((chat_id, removed.start_msg_id), None)
    _db_delete_active_game(chat_id, removed.id)
    await delete_messages_safe(chat_id, [removed.start_msg_id])
    forwarded = removed.forwarded_msg_id
    if forwarded is not None:
        await delete_messages_safe(TARGET_GROUP_GUID, [forwarded])

def _game_warning(chat_id, game_id):
    games = active_games.get(chat_id)
    if not games:
        return
    game = games.get(game_id)
    if game is None or game.timeout_warned:
        return
    game.timeout_warned = True
    spawn(send_game_timeout_warning(chat_id, game, WARNING_AFTER_HOURS))

def _game_close(chat_id, game_id):
    games = active_games.get(chat_id)
    if not games:
        return
    game = games.get(game_id)
    if game is None or game.closing:
        return
    game.closing = True
    spawn(close_expired_game(chat_id, game))

def schedule_auto_stats():
    global AUTO_STATS_HANDLE
    if not AUTO_STATS_ENABLED or not AUTO_STATS_TIME:
        return
    now = datetime.now(TEHRAN_TZ)
    try:
        hour, minute = map(int, AUTO_STATS_TIME.split(":"))
    except ValueError:
        return
    target = now.replace(hour=hour, minute=minute, second=0, microsecond=0)
    if target <= now:
        target += timedelta(days=1)
    delay = (target - now).total_seconds()
    AUTO_STATS_HANDLE = asyncio.get_running_loop().call_later(delay, auto_stats_fire)

def auto_stats_fire():
    global LAST_AUTO_STATS_DATE, AUTO_STATS_HANDLE
    if not AUTO_STATS_ENABLED:
        return
    now = datetime.now(TEHRAN_TZ)
    current_time = f"{now.hour:02d}:{now.minute:02d}"
    if current_time != AUTO_STATS_TIME:
        schedule_auto_stats()
        return
    today = get_shamsi_date()
    if today != LAST_AUTO_STATS_DATE and IS_BOT_ACTIVE:
        LAST_AUTO_STATS_DATE = today
        _db_enqueue((30, "last_auto_stats_date", today))
        async def _send():
            for guid in list(bot_groups.keys()):
                if guid == BROADCAST_GROUP_GUID:
                    continue
                if not is_group_subscribed(guid):
                    continue
                try:
                    text = await generate_daily_stats_text(group_guid=guid)
                    await send_message_safe(guid, text, auto_delete=0)
                except Exception as error:
                    log_error("auto_stats_send", error)
        spawn(_send())
    schedule_auto_stats()

def _delete_extra(banner, base_ids):
    ids = list(base_ids)
    cmd = getattr(banner, "command_msg_id", None)
    if cmd is not None:
        ids.append(cmd)
    return ids

def expire_pending(chat_id, user_guid, preview_msg_id):
    key = (chat_id, preview_msg_id)
    if key in processing_previews:
        return
    banner = pending_banners.get((chat_id, user_guid))
    if banner is None:
        return
    if banner.preview_msg_id != preview_msg_id:
        return
    pending_banners.pop((chat_id, user_guid), None)
    pending_by_preview.pop(key, None)
    _db_delete_pending_start(chat_id, user_guid)
    task = banner.download_task
    if task is not None and not task.done():
        task.cancel()
    to_delete = _delete_extra(banner, [preview_msg_id])
    spawn(delete_messages_safe(banner.chat_id, to_delete))

def expire_pending_end(chat_id, user_guid, preview_msg_id):
    key = (chat_id, preview_msg_id)
    if key in processing_previews:
        return
    end_data = pending_ends.get((chat_id, user_guid))
    if end_data is None:
        return
    if end_data.preview_msg_id != preview_msg_id:
        return
    pending_ends.pop((chat_id, user_guid), None)
    pending_end_by_preview.pop(key, None)
    _db_delete_pending_end(chat_id, user_guid)
    task = end_data.download_task
    if task is not None and not task.done():
        task.cancel()
    to_delete = _delete_extra(end_data, [preview_msg_id])
    spawn(delete_messages_safe(end_data.chat_id, to_delete))

def _start_signature(scenario_caption, builder_en, should_forward):
    return ("S", (scenario_caption or "").strip(), (builder_en or "").strip().lower(), bool(should_forward))

def _end_signature(game_id, winner, should_forward):
    return ("E", str(game_id), (winner or "").strip().lower(), bool(should_forward))

def _has_pending_start_signature(signature):
    for banner in pending_banners.values():
        if getattr(banner, "signature", None) == signature:
            return True
    return False

def _has_pending_end_signature(signature):
    for end_data in pending_ends.values():
        if getattr(end_data, "signature", None) == signature:
            return True
    return False

async def _get_replied_photo_info(update):
    message = getattr(update, "message", None)
    if message is None:
        return None
    reply_id = getattr(message, "reply_to_message_id", None)
    if not reply_id:
        return None
    reply_msg = getattr(message, "reply_to_message", None) or getattr(message, "reply_to", None)
    if reply_msg is None:
        try:
            result = await bot.get_messages_by_id(update.object_guid, [reply_id])
        except Exception as error:
            log_error("get_replied_photo_info", error)
            return None
        messages = getattr(result, "messages", None)
        if messages is None and isinstance(result, dict):
            messages = result.get("messages")
        if messages is None:
            messages = result if isinstance(result, (list, tuple)) else ([result] if result else [])
        target = None
        for m in messages or []:
            mid = m.get("message_id") if isinstance(m, dict) else getattr(m, "message_id", None)
            if mid is not None and str(mid) == str(reply_id):
                target = m
                break
        if target is None and messages:
            target = messages[0]
        reply_msg = target
    if reply_msg is None:
        return None
    file_inline = getattr(reply_msg, "file_inline", None)
    if file_inline is None and isinstance(reply_msg, dict):
        file_inline = reply_msg.get("file_inline")
    if file_inline is None:
        return None
    author = _extract_author_guid(reply_msg)
    file_meta = _collect_file_meta(file_inline)
    return author, file_inline, file_meta, reply_id

async def _try_reply_photo_command(update, normalized):
    start_match = START_REGEX.match(normalized)
    end_match = None if start_match else END_REGEX.match(normalized)
    if not start_match and not end_match:
        return False
    info = await _get_replied_photo_info(update)
    if info is None:
        return False
    photo_author, file_inline, file_meta, photo_msg_id = info
    reply_author = update.author_guid or ""
    if start_match:
        await _process_start_from_reply(
            update, start_match, photo_author, file_inline, file_meta, photo_msg_id, reply_author,
        )
    else:
        await _process_end_from_reply(
            update, end_match, photo_author, file_inline, file_meta, photo_msg_id, reply_author,
        )
    return True

async def _process_start_from_reply(update, match, photo_author, file_inline, file_meta,
                                     photo_msg_id, reply_author):
    chat_id = update.object_guid
    download_task = None
    try:
        scenario_part = match.group(1).strip()
        builder_fa = match.group(2).strip()
        should_forward = match.group(3) is not None
        scenario_caption = _build_scenario_caption(scenario_part)
        builder_en, corrected_name = normalize_builder_name(builder_fa)
        signature = _start_signature(scenario_caption, builder_en, should_forward)
        if _has_pending_start_signature(signature):
            await respond_and_cleanup(
                update,
                "⚠️ پیش‌نمایشی با همین اطلاعات در انتظار تأیید است. لطفاً تا پایان مهلت صبر کنید.",
            )
            return
        download_task = asyncio.create_task(bot.download(file_inline))
        download_task.add_done_callback(_silent_done)
        now = get_shamsi_now()
        caption = (
            f"🌱بِه نامِ خوبی راستی و پاکی 🌱\n\n"
            f"🧑‍💻سازنده دک: ✺ DoN 𖤍 {builder_en}✺\n\n"
            f"📜سناریو: {scenario_caption}\n\n"
            f"⏱︎ساعت شروع : {now}\n\n"
            f"🔖برای عضویت و ارتباط با لیدر گروه:\n\n@Don55555\n\n"
            f"𒆜ادب احترام میاره❥︎احترام اعتبار𒆜"
        )
        correction_note = ""
        if corrected_name:
            correction_note = f"\n\n⚠️ نام '{builder_fa}' به '{corrected_name}' اصلاح شد."
        allowed_users = frozenset(u for u in (photo_author, reply_author) if u)
        _cancel_old_banner(chat_id, reply_author)
        banner_data = BannerData(
            chat_id, file_inline, download_task, caption, file_meta,
            should_forward, scenario_caption, builder_en, now, reply_author,
            builder_fa, photo_msg_id,
        )
        banner_data.signature = signature
        banner_data.allowed_users = allowed_users
        banner_data.command_msg_id = update.message_id
        pending_banners[(chat_id, reply_author)] = banner_data
        expire_secs = get_pending_expire_seconds()
        preview_text = (
            f"⚠️ پیش‌نمایش بنر (از طریق ریپلای){correction_note}\n\n{caption}\n\n"
            f"⏳ مدت اعتبار: {expire_secs} ثانیه\n"
            "آیا اطلاعات صحیح است؟\n"
            "✅ برای تایید کلمه بله را ریپلای کنید.\n"
            "❌ برای رد کردن کلمه نه را ریپلای کنید."
        )
        preview_msg = await bot.send_message(
            object_guid=chat_id, text=preview_text, reply_to_message_id=update.message_id,
        )
        preview_msg_id = getattr(preview_msg, "message_id", None)
        if preview_msg_id is None:
            preview_msg_id = extract_message_id(preview_msg)
        if preview_msg_id is None:
            pending_banners.pop((chat_id, reply_author), None)
            if not download_task.done():
                download_task.cancel()
            return
        banner_data.preview_msg_id = preview_msg_id
        pending_by_preview[(chat_id, preview_msg_id)] = reply_author
        banner_data.expire_handle = asyncio.get_running_loop().call_later(
            expire_secs, expire_pending, chat_id, reply_author, preview_msg_id,
        )
        _db_save_pending_start(chat_id, reply_author, banner_data)
    except Exception as error:
        if download_task is not None and not download_task.done():
            download_task.cancel()
        pending_banners.pop((chat_id, reply_author), None)
        log_error("_process_start_from_reply", error)

async def _process_end_from_reply(update, match, photo_author, file_inline, file_meta,
                                  photo_msg_id, reply_author):
    chat_id = update.object_guid
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    download_task = None
    try:
        winner = match.group(1).strip()
        should_forward = match.group(2) is not None
        games = active_games.get(chat_id)
        if not games:
            await respond_and_cleanup(update, "📭 بازی فعالی ثبت نشده است.")
            return
        game = None
        if reply_id:
            indexed = start_message_index.get((chat_id, reply_id))
            if indexed is not None:
                game = games.get(indexed)
        if game is None:
            game = next(iter(games.values()), None)
        if game is None:
            await respond_and_cleanup(update, "📭 بازی فعالی ثبت نشده است.")
            return
        signature = _end_signature(game.id, winner, should_forward)
        if _has_pending_end_signature(signature):
            await respond_and_cleanup(
                update,
                "⚠️ پیش‌نمایش پایانی با همین اطلاعات در انتظار تأیید است. لطفاً تا پایان مهلت صبر کنید.",
            )
            return
        download_task = asyncio.create_task(bot.download(file_inline))
        download_task.add_done_callback(_silent_done)
        now = get_shamsi_now()
        caption = (
            f"🏆🏆🏆🏆🏆🏆🏆🏆\n\n"
            f"🎞سناریو: {game.scenario_caption}\n\n"
            f"🧑‍💻سازنده لابی: ✺DσN 𖤍 {game.builder}✺\n\n"
            f"🥇برنده : {winner} ➪ 🏆\n\n"
            f"⏱︎ساعت پایان : {now}\n\n"
            f"مافیا های زندگیت رو بشناس 🔥🔥🔥\n\n"
            f"🔖عضویت و ارتباط با لیدر گروه:\n\n@DoN55555\n\n"
            f"𒆜ادب احترام میاره❥︎احترام اعتبار𒆜"
        )
        allowed_users = frozenset(u for u in (photo_author, reply_author) if u)
        _cancel_old_end(chat_id, reply_author)
        end_data = EndData(
            chat_id, game.id, file_inline, download_task, caption, file_meta,
            should_forward, winner, now, reply_author, photo_msg_id,
        )
        end_data.signature = signature
        end_data.allowed_users = allowed_users
        end_data.command_msg_id = update.message_id
        pending_ends[(chat_id, reply_author)] = end_data
        expire_secs = get_pending_expire_seconds()
        preview_text = (
            f"⚠️ پیش‌نمایش بنر پایان (از طریق ریپلای)\n\n{caption}\n\n"
            f"⏳ مدت اعتبار: {expire_secs} ثانیه\n"
            "آیا اطلاعات صحیح است؟\n"
            "✅ برای تایید کلمه بله را ریپلای کنید.\n"
            "❌ برای رد کردن کلمه نه را ریپلای کنید."
        )
        preview_msg = await bot.send_message(
            object_guid=chat_id, text=preview_text, reply_to_message_id=update.message_id,
        )
        preview_msg_id = getattr(preview_msg, "message_id", None)
        if preview_msg_id is None:
            preview_msg_id = extract_message_id(preview_msg)
        if preview_msg_id is None:
            pending_ends.pop((chat_id, reply_author), None)
            if not download_task.done():
                download_task.cancel()
            return
        end_data.preview_msg_id = preview_msg_id
        pending_end_by_preview[(chat_id, preview_msg_id)] = reply_author
        end_data.expire_handle = asyncio.get_running_loop().call_later(
            expire_secs, expire_pending_end, chat_id, reply_author, preview_msg_id,
        )
        _db_save_pending_end(chat_id, reply_author, end_data)
    except Exception as error:
        if download_task is not None and not download_task.done():
            download_task.cancel()
        pending_ends.pop((chat_id, reply_author), None)
        log_error("_process_end_from_reply", error)

def _collect_file_meta(file_inline):
    meta = {}
    file_name = getattr(file_inline, "file_name", None)
    width = getattr(file_inline, "width", None)
    height = getattr(file_inline, "height", None)
    if file_name is not None:
        meta["file_name"] = file_name
    if width is not None:
        meta["width"] = width
    if height is not None:
        meta["height"] = height
    return meta

def _register_group(chat_guid, title=None, member_count=None):
    info = bot_groups.get(chat_guid)
    if info is None:
        bot_groups[chat_guid] = {
            "title": title or "",
            "member_count": member_count if member_count is not None else 0,
        }
        if USE_DATABASE:
            _db_enqueue((14, chat_guid, title or "", member_count or 0))
        return True
    changed = False
    if title is not None and title != info.get("title"):
        info["title"] = title
        changed = True
    if member_count is not None and member_count != info.get("member_count"):
        info["member_count"] = member_count
        changed = True
    if changed and USE_DATABASE:
        _db_enqueue((14, chat_guid, info.get("title", ""), info.get("member_count", 0)))
    return False

def _parse_group_obj(group):
    if group is None:
        return None
    if isinstance(group, dict):
        guid = group.get("group_guid") or group.get("object_guid")
        title = group.get("group_title") or group.get("title") or ""
        try:
            count = int(group.get("count_members") or group.get("member_count") or 0)
        except Exception:
            count = 0
    else:
        guid = getattr(group, "group_guid", None) or getattr(group, "object_guid", None)
        title = getattr(group, "group_title", "") or getattr(group, "title", "") or ""
        try:
            count = int(getattr(group, "count_members", 0) or getattr(group, "member_count", 0) or 0)
        except Exception:
            count = 0
        if not guid:
            try:
                d = vars(group)
                if isinstance(d, dict):
                    guid = d.get("group_guid") or d.get("object_guid")
                    title = d.get("group_title") or d.get("title") or title
                    try:
                        count = int(d.get("count_members") or d.get("member_count") or count)
                    except Exception:
                        pass
            except Exception:
                pass
    if guid and isinstance(guid, str) and guid.startswith("g"):
        return {"guid": guid, "title": title, "member_count": count}
    return None

def _deep_find_group(obj, seen, depth):
    if depth > 5 or obj is None:
        return None
    if isinstance(obj, (str, int, float, bool, bytes)):
        return None
    try:
        oid = id(obj)
    except Exception:
        return None
    if oid in seen:
        return None
    seen.add(oid)
    if isinstance(obj, dict):
        if isinstance(obj.get("group_guid"), str):
            return _parse_group_obj(obj)
        for v in obj.values():
            r = _deep_find_group(v, seen, depth + 1)
            if r:
                return r
        return None
    if isinstance(obj, (list, tuple)):
        for v in obj:
            r = _deep_find_group(v, seen, depth + 1)
            if r:
                return r
        return None
    try:
        d = vars(obj)
        if isinstance(d, dict):
            r = _deep_find_group(d, seen, depth + 1)
            if r:
                return r
    except Exception:
        pass
    for attr in ("group", "chat", "chat_update", "original_update",
                 "message_update", "abs_object", "result"):
        try:
            v = getattr(obj, attr, None)
        except Exception:
            continue
        if v is None:
            continue
        r = _deep_find_group(v, seen, depth + 1)
        if r:
            return r
    return None

def _extract_group_info(result):
    if result is None:
        return None
    if isinstance(result, (list, tuple)):
        if not result:
            return None
        result = result[0]
    info = _parse_group_obj(getattr(result, "group", None))
    if info:
        return info
    candidates = []
    if isinstance(result, dict):
        candidates.append(result)
    else:
        orig = getattr(result, "original_update", None)
        if isinstance(orig, dict):
            candidates.append(orig)
        try:
            d = vars(result)
            if isinstance(d, dict):
                candidates.append(d)
        except Exception:
            pass
        for method_name in ("model_dump", "dict", "to_dict"):
            method = getattr(result, method_name, None)
            if callable(method):
                try:
                    d = method()
                    if isinstance(d, dict):
                        candidates.append(d)
                except Exception:
                    pass
    for cand in candidates:
        if isinstance(cand, dict):
            info = _parse_group_obj(cand.get("group"))
            if info:
                return info
    info = _deep_find_group(result, set(), 0)
    if info:
        return info
    chat_update = getattr(result, "chat_update", None)
    if chat_update is None:
        for cand in candidates:
            if isinstance(cand, dict):
                cu = cand.get("chat_update")
                if cu is not None:
                    chat_update = cu
                    break
    if chat_update is not None:
        if isinstance(chat_update, dict):
            guid = chat_update.get("object_guid")
            title = ""
            chat = chat_update.get("chat") or {}
            if isinstance(chat, dict):
                abs_obj = chat.get("abs_object") or {}
                title = abs_obj.get("title") or ""
        else:
            guid = getattr(chat_update, "object_guid", None)
            title = ""
        if guid and isinstance(guid, str) and guid.startswith("g"):
            return {"guid": guid, "title": title, "member_count": 0}
    logger.warning("_extract_group_info: FAILED. type=%s raw=%r", type(result), result)
    return None

async def _fetch_group_info(group_guid):
    try:
        result = await bot.get_group_info(group_guid=group_guid)
    except Exception as error:
        log_error("get_group_info", error)
        return None
    info = _extract_group_info(result)
    if info is None:
        logger.warning("get_group_info: could not extract group from response: %r", result)
        return None
    _register_group(group_guid, title=info["title"], member_count=info["member_count"])
    return {"title": info["title"], "member_count": info["member_count"]}

async def _refresh_all_group_infos(concurrency=GROUP_INFO_CONCURRENCY):
    guids = list(bot_groups.keys())
    if not guids:
        return
    sem = asyncio.Semaphore(concurrency)
    async def _one(g):
        async with sem:
            await _fetch_group_info(g)
    await asyncio.gather(*[_one(g) for g in guids], return_exceptions=True)

async def _sync_groups_from_api():
    result = None
    for method_name in ("get_chats", "get_dialogs", "get_chat_updates"):
        method = getattr(bot, method_name, None)
        if method is None or not callable(method):
            continue
        try:
            result = await method()
            if result is not None:
                break
        except Exception as error:
            logger.warning("_sync_groups_from_api via %s failed: %s", method_name, error)
            result = None
    if result is None:
        return False
    if isinstance(result, dict):
        chats = result.get("chats") or []
    else:
        chats = getattr(result, "chats", None)
        if chats is None:
            chats = result if isinstance(result, list) else []
    for c in chats:
        guid = None
        title = ""
        count = 0
        if isinstance(c, dict):
            abs_obj = c.get("abs_object") or {}
            guid = c.get("object_guid") or abs_obj.get("object_guid")
            title = abs_obj.get("title") or c.get("title") or ""
            try:
                count = int(c.get("count_members") or 0)
            except Exception:
                count = 0
        else:
            abs_obj = getattr(c, "abs_object", None)
            guid = getattr(c, "object_guid", None)
            if abs_obj is not None:
                title = getattr(abs_obj, "title", "") or ""
            else:
                title = getattr(c, "title", "") or ""
            try:
                count = int(getattr(c, "count_members", 0) or 0)
            except Exception:
                count = 0
        if guid and isinstance(guid, str) and guid.startswith("g"):
            _register_group(guid, title=title or None, member_count=count)
    return True

async def _join_group_by_link(link):
    link = (link or "").strip()
    if not link:
        return None, "⚠️ لینک خالیه"
    result = None
    try:
        if hasattr(bot, "join_group"):
            try:
                result = await bot.join_group(link=link)
            except TypeError:
                hash_part = link.rstrip("/").split("/")[-1]
                result = await bot.builder("joinGroup", input={"hash_link": hash_part})
        else:
            hash_part = link.rstrip("/").split("/")[-1]
            result = await bot.builder("joinGroup", input={"hash_link": hash_part})
    except Exception as error:
        log_error("join_group", error)
        return None, f"❌ خطا در جوین: {error}"
    if result is None:
        return None, "❌ پاسخی از سرور دریافت نشد."
    info = _extract_group_info(result)
    if info is None:
        logger.warning("join_group: could not extract group from response: %r", result)
        return None, (
            "❌ ربات به گروه جوین شد ولی نتونست اطلاعات گروه رو بگیره.\n"
            "این معمولاً یعنی جوین موفق نبوده.\n\n"
            "🔸 اگه مطمئنی ربات تو گروهه، یه بار «مدیریت گروه ها» بزن."
        )
    _register_group(info["guid"], title=info["title"], member_count=info["member_count"])
    return info, None

async def _leave_group_by_guid(group_guid):
    if not group_guid or not isinstance(group_guid, str) or not group_guid.startswith("g"):
        logger.warning("_leave_group_by_guid: invalid guid=%r", group_guid)
        return False
    logger.info("_leave_group_by_guid: leaving %s", group_guid)
    leave_method = getattr(bot, "leave_group", None)
    if callable(leave_method):
        try:
            await leave_method(group_guid=group_guid)
        except Exception as error:
            log_error("leave_group", error)
            return False
    else:
        try:
            await bot.builder("leaveGroup", input={"group_guid": group_guid})
        except Exception as error:
            log_error("leave_group_builder", error)
            return False
    bot_groups.pop(group_guid, None)
    group_subscriptions.pop(group_guid, None)
    group_game_stats.pop(group_guid, None)
    active_games.pop(group_guid, None)
    for k in [k for k in start_message_index if k[0] == group_guid]:
        start_message_index.pop(k, None)
    for k in [k for k in pending_by_preview if k[0] == group_guid]:
        pending_by_preview.pop(k, None)
    for k in [k for k in pending_end_by_preview if k[0] == group_guid]:
        pending_end_by_preview.pop(k, None)
    for k in [k for k in pending_banners if k[0] == group_guid]:
        pending_banners.pop(k, None)
    for k in [k for k in pending_ends if k[0] == group_guid]:
        pending_ends.pop(k, None)
    if USE_DATABASE:
        _db_enqueue((15, group_guid))
    return True

async def resolve_target_guid(identifier):
    identifier = identifier.strip()
    if OBJECT_ID_REGEX.match(identifier):
        return identifier
    if identifier.startswith("@"):
        identifier = identifier[1:]
    if identifier.startswith("https://rubika.ir/join"):
        try:
            if "/joinc" in identifier:
                result = await bot.channel_preview_by_join_link(identifier)
                return result.channel.channel_guid
            result = await bot.group_preview_by_join_link(identifier)
            return result.group.group_guid
        except Exception as error:
            raise ValueError("لینک نامعتبر است.") from error
    try:
        result = await bot.get_object_by_username(identifier)
        if hasattr(result, "user"):
            return result.user.user_guid
        if hasattr(result, "group"):
            return result.group.group_guid
        if hasattr(result, "channel"):
            return result.channel.channel_guid
    except Exception as error:
        raise ValueError("یوزرنیم یا شناسه معتبر نیست.") from error
    raise ValueError("نوع شیء شناسایی نشد.")

def _extract_author_guid(message_obj):
    if message_obj is None:
        return None
    if isinstance(message_obj, dict):
        user = message_obj.get("user")
        if isinstance(user, dict):
            guid = user.get("user_guid")
            if guid:
                return guid
        for field in ("author_object_guid", "author_guid", "from_object_guid"):
            value = message_obj.get(field)
            if value:
                return value
        return None
    user = getattr(message_obj, "user", None)
    if user is not None:
        guid = getattr(user, "user_guid", None)
        if guid:
            return guid
    for field in ("author_object_guid", "author_guid", "from_object_guid"):
        value = getattr(message_obj, field, None)
        if value:
            return value
    return None

async def _fetch_reply_message(update):
    message = getattr(update, "message", None)
    if message is None:
        return None, None
    reply_id = getattr(message, "reply_to_message_id", None)
    if not reply_id:
        return None, None
    author = None
    text = None
    reply_msg = getattr(message, "reply_to_message", None) or getattr(message, "reply_to", None)
    if reply_msg is not None:
        author = _extract_author_guid(reply_msg)
        if isinstance(reply_msg, dict):
            raw = reply_msg.get("text") or reply_msg.get("caption") or ""
        else:
            raw = getattr(reply_msg, "text", None) or getattr(reply_msg, "caption", None) or ""
        text = raw.strip() or None
        if author and text:
            return author, text
    try:
        result = await bot.get_messages_by_id(update.object_guid, [reply_id])
    except Exception as error:
        log_error("fetch_reply_message", error)
        return author, text
    messages = getattr(result, "messages", None)
    if messages is None and isinstance(result, dict):
        messages = result.get("messages")
    if messages is None:
        messages = result if isinstance(result, (list, tuple)) else ([result] if result is not None else [])
    if not messages:
        return author, text
    target = None
    for msg in messages:
        if isinstance(msg, dict):
            mid = msg.get("message_id")
        else:
            mid = getattr(msg, "message_id", None)
        if mid is not None and str(mid) == str(reply_id):
            target = msg
            break
    if target is None:
        target = messages[0]
    if author is None:
        author = _extract_author_guid(target)
    if text is None:
        if isinstance(target, dict):
            raw = target.get("text") or target.get("caption") or ""
        else:
            raw = getattr(target, "text", None) or getattr(target, "caption", None) or ""
        text = raw.strip() or None
    return author, text

async def get_reply_author_guid(update):
    author, _ = await _fetch_reply_message(update)
    return author

async def _get_reply_message_text(update):
    _, text = await _fetch_reply_message(update)
    return text

async def resolve_target_or_respond(update, identifier):
    target_guid = None
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    if reply_id:
        target_guid = await get_reply_author_guid(update)
    if target_guid is None and identifier:
        try:
            target_guid = await resolve_target_guid(identifier)
        except ValueError as error:
            await respond_and_cleanup(update, f"⚠️ {error}")
            return None
    if target_guid is None:
        await respond_and_cleanup(update, "❌ کاربری مشخص نشد. ریپلای کنید یا شناسه/یوزرنیم را بنویسید.")
        return None
    return target_guid

async def _get_self_guid():
    global _SELF_GUID
    if _SELF_GUID:
        return _SELF_GUID
    for attr in ("user_guid", "guid", "me_guid", "my_guid"):
        value = getattr(bot, attr, None)
        if value and isinstance(value, str) and value.startswith("u"):
            _SELF_GUID = value
            return value
    for method_name in ("get_me", "get_my_info", "get_self_info", "get_current_user"):
        method = getattr(bot, method_name, None)
        if method is None:
            continue
        try:
            result = await method()
        except Exception as error:
            logger.debug("get_self_guid via %s failed: %s", method_name, error)
            continue
        user = getattr(result, "user", None)
        if user is not None:
            guid = getattr(user, "user_guid", None)
            if guid:
                _SELF_GUID = guid
                return guid
        guid = getattr(result, "user_guid", None)
        if guid:
            _SELF_GUID = guid
            return guid
        if isinstance(result, dict):
            user = result.get("user")
            if isinstance(user, dict):
                guid = user.get("user_guid")
                if guid:
                    _SELF_GUID = guid
                    return guid
    return None

async def _fetch_group_members(group_guid):
    members = []
    seen = set()
    start_id = None
    iterations = 0
    while iterations < GROUP_FETCH_MAX_ITER:
        iterations += 1
        try:
            result = await bot.get_group_all_members(group_guid=group_guid, start_id=start_id)
        except Exception as error:
            log_error("get_group_all_members", error)
            break
        if isinstance(result, dict):
            in_chat = result.get("in_chat_members") or []
            has_continue = bool(result.get("has_continue"))
        else:
            in_chat = getattr(result, "in_chat_members", None) or []
            has_continue = bool(getattr(result, "has_continue", False))
        if not in_chat:
            break
        last_guid = None
        for m in in_chat:
            if isinstance(m, dict):
                guid = m.get("member_guid")
                mtype = m.get("member_type")
                fn = m.get("first_name") or ""
                ln = m.get("last_name") or ""
            else:
                guid = getattr(m, "member_guid", None)
                mtype = getattr(m, "member_type", None)
                fn = getattr(m, "first_name", "") or ""
                ln = getattr(m, "last_name", "") or ""
            if not guid or guid in seen:
                continue
            if mtype and mtype != "User":
                continue
            seen.add(guid)
            last_guid = guid
            display = f"{_clean_name_part(fn)} {_clean_name_part(ln)}".strip() or "بدون نام"
            members.append((guid, display))
        if not has_continue:
            break
        if not last_guid or last_guid == start_id:
            break
        start_id = last_guid
    return members

def _build_tag_messages(members, limit, max_mentions=MAX_MENTIONS_PER_MSG):
    messages = []
    current_text_parts = []
    current_parts = []
    current_len = 0
    sep_len = _utf16_len(TAG_SEPARATOR)
    for guid, display in members:
        dlen = _utf16_len(display)
        if dlen <= 0:
            continue
        projected = current_len + sep_len + dlen if current_parts else dlen
        will_exceed_length = current_parts and projected > limit
        will_exceed_count = current_parts and len(current_parts) >= max_mentions
        if will_exceed_length or will_exceed_count:
            messages.append({"text": "".join(current_text_parts), "metadata": {"meta_data_parts": current_parts}})
            current_text_parts = []
            current_len = 0
            current_parts = []
        if current_parts:
            current_text_parts.append(TAG_SEPARATOR)
            current_len += sep_len
        start_index = current_len
        current_text_parts.append(display)
        current_len += dlen
        current_parts.append({
            "type": "MentionText",
            "from_index": start_index,
            "length": dlen,
            "mention_text_object_guid": guid,
            "mention_text_user_id": guid,
            "mention_text_object_type": "User",
        })
    if current_parts:
        messages.append({"text": "".join(current_text_parts), "metadata": {"meta_data_parts": current_parts}})
    return messages

async def tag_all(update, match=None):
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    chat_guid = update.object_guid
    await delete_messages_safe(chat_guid, [update.message_id])
    members = await _fetch_group_members(chat_guid)
    self_guid = await _get_self_guid()
    if self_guid:
        members = [(g, d) for g, d in members if g != self_guid]
    if not members:
        await send_message_safe(chat_guid, "📭 هیچ عضوی برای تگ کردن یافت نشد.")
        return
    messages = _build_tag_messages(members, TAG_CHUNK_LIMIT)
    if not messages:
        return
    for i, payload in enumerate(messages):
        kwargs = {"object_guid": chat_guid, "text": payload["text"]}
        if payload.get("metadata"):
            kwargs["metadata"] = payload["metadata"]
        if reply_id:
            kwargs["reply_to_message_id"] = reply_id
        try:
            await bot.send_message(**kwargs)
        except Exception as error:
            logger.warning("tag_all_send metadata failed, trying plain: %s", error)
            kwargs.pop("metadata", None)
            try:
                await bot.send_message(**kwargs)
            except Exception as error2:
                log_error("tag_all_send", error2)
        if i < len(messages) - 1:
            await asyncio.sleep(TAG_SEND_INTERVAL)

async def _broadcast_worker(group_guid, targets, payload, report_to):
    global _active_broadcast
    sent = 0
    failed = 0
    completed = False
    total = len(targets)
    is_forward = payload.get("kind") == "forward"
    try:
        for idx, target in enumerate(targets):
            try:
                if is_forward:
                    await asyncio.wait_for(
                        bot.forward_messages(
                            from_object_guid=payload["from_guid"],
                            message_ids=[payload["msg_id"]],
                            to_object_guid=target,
                        ),
                        timeout=30,
                    )
                else:
                    await bot.send_message(object_guid=target, text=payload["text"])
                sent += 1
            except Exception as error:
                failed += 1
                logger.warning("broadcast to %s failed: %s", target, error)
            if idx < total - 1:
                await asyncio.sleep(BROADCAST_INTERVAL)
        completed = True
    finally:
        _active_broadcast = None
        if completed:
            report = (
                f"📢 فور همگانی تکمیل شد.\n"
                f"👥 گیرندگان: {total}\n"
                f"✅ موفق: {sent}\n"
                f"❌ ناموفق: {failed}"
            )
            try:
                await send_message_safe(report_to, report)
            except Exception:
                pass

async def broadcast_all(update, match):
    global _active_broadcast
    if _active_broadcast is not None and not _active_broadcast.done():
        await respond_and_cleanup(update, "⚠️ یک فور همگانی در حال اجراست. ابتدا «فور لغو» بزنید.")
        return
    body = (match.group(1) or "").strip()
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    if body:
        payload = {"kind": "text", "text": body}
    elif reply_id:
        payload = {"kind": "forward", "from_guid": update.object_guid, "msg_id": reply_id}
    else:
        await respond_and_cleanup(
            update,
            "⚠️ متن پیام خالی است.\n"
            "دستور: فور همگانی متن پیام\n"
            "یا: ریپلای روی یک پیام (متن/نظرسنجی/عکس/فایل) + فور همگانی",
        )
        return
    group_guid = update.object_guid
    await delete_messages_safe(group_guid, [update.message_id])
    members = await _fetch_group_members(group_guid)
    if not members:
        await send_message_safe(group_guid, "📭 هیچ عضوی برای ارسال یافت نشد.")
        return
    self_guid = await _get_self_guid()
    targets = [g for g, _ in members if g != self_guid]
    if not targets:
        await send_message_safe(group_guid, "📭 هیچ گیرنده‌ای باقی نماند.")
        return
    kind_label = "متن" if payload["kind"] == "text" else "پیام فورواردی"
    await send_message_safe(
        group_guid,
        f"📢 شروع فور همگانی ({kind_label}) به {len(targets)} کاربر.\n"
        f"⏱ هر {BROADCAST_INTERVAL} ثانیه یک ارسال.\n"
        f"برای لغو: فور لغو یا لغو فور",
    )
    _active_broadcast = spawn(_broadcast_worker(group_guid, targets, payload, group_guid))

async def cancel_broadcast(update, match=None):
    global _active_broadcast
    if _active_broadcast is None or _active_broadcast.done():
        await respond_and_cleanup(update, "⚠️ هیچ فور همگانی در حال اجرا نیست.")
        return
    _active_broadcast.cancel()
    await respond_and_cleanup(update, "🛑 درخواست لغو فور همگانی ثبت شد.")

async def delete_by_reply(update, match=None):
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    if not reply_id:
        await respond_and_cleanup(update, "⚠️ روی پیام مورد نظر ریپلای کنید و سپس «حذف» را بزنید.")
        return
    try:
        await bot.delete_messages(object_guid=update.object_guid, message_ids=[reply_id])
        await delete_messages_safe(update.object_guid, [update.message_id])
    except Exception as error:
        log_error("delete_by_reply", error)
        await respond_and_cleanup(update, "❌ خطا در حذف پیام.")

async def pin_by_reply(update, match=None):
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    if not reply_id:
        await respond_and_cleanup(update, "⚠️ روی پیام مورد نظر ریپلای کنید و سپس «پین» را بزنید.")
        return
    try:
        await bot.set_pin_message(object_guid=update.object_guid, message_id=reply_id, action="Pin")
        await respond_and_cleanup(update, "📌 پیام پین شد.")
    except Exception as error:
        log_error("pin_by_reply", error)
        await respond_and_cleanup(update, "❌ خطا در پین کردن پیام.")

async def unpin_by_reply(update, match=None):
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    if not reply_id:
        await respond_and_cleanup(update, "⚠️ روی پیام پین‌شده ریپلای کنید و سپس «انپین» را بزنید.")
        return
    try:
        await bot.set_pin_message(object_guid=update.object_guid, message_id=reply_id, action="Unpin")
        await respond_and_cleanup(update, "📌 پین پیام برداشته شد.")
    except Exception as error:
        log_error("unpin_by_reply", error)
        await respond_and_cleanup(update, "❌ خطا در برداشتن پین.")

async def admin_stop(update, match=None):
    set_bot_active(False)
    await respond_and_cleanup(update, "🛑 ربات متوقف شد.")

async def admin_start(update, match=None):
    set_bot_active(True)
    await respond_and_cleanup(update, "✅ ربات راه‌اندازی شد.")

async def set_auto_stats(update, match):
    global AUTO_STATS_ENABLED, AUTO_STATS_TIME, LAST_AUTO_STATS_DATE, AUTO_STATS_HANDLE
    AUTO_STATS_ENABLED = True
    AUTO_STATS_TIME = match.group(1).translate(DIGIT_TABLE)
    hour, minute = map(int, AUTO_STATS_TIME.split(":"))
    AUTO_STATS_TIME = f"{hour:02d}:{minute:02d}"
    LAST_AUTO_STATS_DATE = ""
    if AUTO_STATS_HANDLE is not None:
        AUTO_STATS_HANDLE.cancel()
    schedule_auto_stats()
    _db_enqueue((30, "auto_stats_enabled", "1"))
    _db_enqueue((30, "auto_stats_time", AUTO_STATS_TIME))
    _db_enqueue((30, "last_auto_stats_date", ""))
    await respond_and_cleanup(update, f"⏰ آمار خودکار برای ساعت {AUTO_STATS_TIME} فعال شد.")

async def disable_auto_stats(update, match=None):
    global AUTO_STATS_ENABLED, AUTO_STATS_HANDLE
    AUTO_STATS_ENABLED = False
    if AUTO_STATS_HANDLE is not None:
        AUTO_STATS_HANDLE.cancel()
    AUTO_STATS_HANDLE = None
    _db_enqueue((30, "auto_stats_enabled", "0"))
    await respond_and_cleanup(update, "🛑 آمار خودکار غیرفعال شد.")

async def set_auto_delete(update, match):
    global AUTO_DELETE_SECONDS
    seconds = int(match.group(1).translate(DIGIT_TABLE))
    if seconds < 1:
        await respond_and_cleanup(update, "⚠️ زمان باید حداقل ۱ ثانیه باشد.")
        return
    if seconds > 86400:
        await respond_and_cleanup(update, "⚠️ زمان نباید بیشتر از ۲۴ ساعت باشد.")
        return
    AUTO_DELETE_SECONDS = seconds
    _db_enqueue((30, "auto_delete_seconds", str(seconds)))
    await respond_and_cleanup(update, f"⏱️ حذف خودکار روی {seconds} ثانیه تنظیم شد.\n📌 پیش‌نمایش بنر هم از این تنظیم پیروی می‌کند.")

async def disable_auto_delete(update, match=None):
    global AUTO_DELETE_SECONDS
    AUTO_DELETE_SECONDS = None
    _db_enqueue((30, "auto_delete_seconds", "none"))
    await respond_and_cleanup(update, f"🛑 حذف خودکار پیام‌ها غیرفعال شد.\n📌 پیش‌نمایش بنر از تایمر {PENDING_FALLBACK_SECONDS} ثانیه‌ای استفاده می‌کند.")

async def block_user(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    if _is_protected_admin(target_guid):
        await respond_and_cleanup(update, "⛔ نمی‌توانید ادمین اصلی یا جانشین را بلاک کنید.")
        return
    was_special = target_guid in SPECIAL_USERS
    SPECIAL_USERS.discard(target_guid)
    if target_guid in BLOCKED_USERS:
        await respond_and_cleanup(update, f"⚠️ کاربر `{target_guid}` قبلاً بلاک شده است.")
        if was_special:
            _db_update_access(target_guid, "special", "remove")
        return
    BLOCKED_USERS.add(target_guid)
    note = " و از لیست ویژه حذف شد" if was_special else ""
    await respond_and_cleanup(update, f"🚫 کاربر `{target_guid}` بلاک شد{note}.")
    _db_update_access(target_guid, "blocked", "add")
    if was_special:
        _db_update_access(target_guid, "special", "remove")

async def unblock_user(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    if target_guid in ADMIN_GUIDS or target_guid in SUPER_ADMIN_GUIDS:
        await respond_and_cleanup(update, "⚠️ ادمین‌ها در لیست بلاک ربات قرار نمی‌گیرند.")
        return
    if target_guid not in BLOCKED_USERS:
        await respond_and_cleanup(update, f"⚠️ کاربر `{target_guid}` در لیست بلاک نیست.")
        return
    BLOCKED_USERS.discard(target_guid)
    _db_update_access(target_guid, "blocked", "remove")
    await send_message_safe(target_guid, "✅ شما از لیست بلاک ربات خارج شدید.")
    await respond_and_cleanup(update, f"🔓 کاربر `{target_guid}` از بلاک خارج شد.")

async def special_user(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    was_blocked = target_guid in BLOCKED_USERS
    BLOCKED_USERS.discard(target_guid)
    if target_guid in SPECIAL_USERS:
        await respond_and_cleanup(update, f"⭐ کاربر `{target_guid}` قبلاً ویژه شده است.")
        if was_blocked:
            _db_update_access(target_guid, "blocked", "remove")
        return
    SPECIAL_USERS.add(target_guid)
    note = " و از بلاک خارج شد" if was_blocked else ""
    await respond_and_cleanup(update, f"⭐ کاربر `{target_guid}` ویژه شد{note}.")
    _db_update_access(target_guid, "special", "add")
    if was_blocked:
        _db_update_access(target_guid, "blocked", "remove")

async def close_group(update, match=None):
    try:
        await bot.set_group_default_access(update.object_guid, ["ViewMembers", "ViewAdmins", "AddMember"])
        await respond_and_cleanup(update, "🔒 گروه بسته شد.")
    except Exception as error:
        log_error("close_group", error)
        await respond_and_cleanup(update, "❌ خطا در بستن گروه.")

async def open_group(update, match=None):
    try:
        await bot.set_group_default_access(update.object_guid, ["ViewMembers", "ViewAdmins", "SendMessages", "AddMember"])
        await respond_and_cleanup(update, "🔓 گروه باز شد.")
    except Exception as error:
        log_error("open_group", error)
        await respond_and_cleanup(update, "❌ خطا در باز کردن گروه.")

async def add_admin(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    if target_guid in ADMIN_GUIDS or target_guid in SUPER_ADMIN_GUIDS:
        await respond_and_cleanup(update, f"⚠️ کاربر `{target_guid}` قبلاً ادمین است.")
        return
    ADMIN_GUIDS.add(target_guid)
    await respond_and_cleanup(update, f"👑 کاربر `{target_guid}` به لیست ادمین‌ها اضافه شد.")
    _db_update_access(target_guid, "admin", "add")

async def remove_admin(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    if target_guid == MAIN_ADMIN_GUID:
        await respond_and_cleanup(update, "⛔ نمی‌توانید ادمین اصلی را عزل کنید.")
        return
    if target_guid in SUPER_ADMIN_GUIDS:
        await respond_and_cleanup(update, f"⛔ کاربر `{target_guid}` جانشین است. ابتدا جانشینی او را لغو کنید.")
        return
    if target_guid not in ADMIN_GUIDS:
        await respond_and_cleanup(update, f"⚠️ کاربر `{target_guid}` ادمین نیست.")
        return
    ADMIN_GUIDS.remove(target_guid)
    await respond_and_cleanup(update, f"❌ کاربر `{target_guid}` از لیست ادمین‌ها حذف شد.")
    _db_update_access(target_guid, "admin", "remove")

async def add_super_admin(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    if target_guid == MAIN_ADMIN_GUID or target_guid in SUPER_ADMIN_GUIDS:
        await respond_and_cleanup(update, f"⚠️ کاربر `{target_guid}` قبلاً جانشین است.")
        return
    SUPER_ADMIN_GUIDS.add(target_guid)
    ADMIN_GUIDS.add(target_guid)
    _db_enqueue((10, target_guid))
    _db_update_access(target_guid, "admin", "add")
    await respond_and_cleanup(update, f"👑 کاربر `{target_guid}` به عنوان جانشین منصوب شد.")

async def remove_super_admin(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    if target_guid == MAIN_ADMIN_GUID:
        await respond_and_cleanup(update, "⛔ نمی‌توانید ادمین اصلی را عزل کنید.")
        return
    if target_guid not in SUPER_ADMIN_GUIDS:
        await respond_and_cleanup(update, f"⚠️ کاربر `{target_guid}` جانشین نیست.")
        return
    SUPER_ADMIN_GUIDS.discard(target_guid)
    _db_enqueue((11, target_guid))
    await respond_and_cleanup(update, f"❌ کاربر `{target_guid}` از لیست جانشین‌ها حذف شد.")

async def list_super_admins(update, match=None):
    lines = [f"👑 ادمین اصلی: `{MAIN_ADMIN_GUID}`", ""]
    if SUPER_ADMIN_GUIDS:
        lines.append("👤 لیست جانشین‌ها:")
        for index, guid in enumerate(sorted(SUPER_ADMIN_GUIDS), 1):
            lines.append(f"{index}. `{guid}`")
    else:
        lines.append("📭 جانشینی تعیین نشده است.")
    await respond_and_cleanup(update, "\n".join(lines))

async def delete_messages_command(update, match):
    count = int(match.group(1).translate(DIGIT_TABLE))
    if count < 1:
        return
    if count > 1000:
        await respond_and_cleanup(update, "⚠️ حداکثر ۱۰۰۰ پیام را می‌توانید حذف کنید.")
        return
    try:
        result = await bot.get_messages(update.object_guid, max_id="0", limit=count, sort="FromMax")
        ids = extract_message_ids(result)[:count]
        if not ids:
            await respond_and_cleanup(update, "📭 پیامی برای حذف یافت نشد.")
            return
        await bot.delete_messages(object_guid=update.object_guid, message_ids=ids)
        await respond_and_cleanup(update, f"🧹 {len(ids)} پیام با موفقیت حذف شد.")
    except Exception as error:
        log_error("delete_messages_command", error)
        await respond_and_cleanup(update, "❌ خطا در حذف پیام‌ها.")

async def ban_user(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    if _is_protected_admin(target_guid):
        await respond_and_cleanup(update, "⛔ نمی‌توانید ادمین اصلی یا جانشین را بن کنید.")
        return
    try:
        await bot.ban_group_member(group_guid=update.object_guid, member_guid=target_guid, action="Set")
        await respond_and_cleanup(update, f"🚫 کاربر `{target_guid}` بن شد.")
    except Exception as error:
        log_error("ban_user", error)
        await respond_and_cleanup(update, "❌ خطا در بن کردن کاربر.")

async def unban_user(update, match):
    target_guid = await resolve_target_or_respond(update, match.group(1))
    if target_guid is None:
        return
    try:
        await bot.ban_group_member(group_guid=update.object_guid, member_guid=target_guid, action="Unset")
        try:
            link_info = await bot.get_group_link(update.object_guid)
            invite_link = getattr(link_info, "join_link", None)
            if invite_link:
                await send_message_safe(target_guid, f"✅ شما از گروه آنبن شدید.\n🔗 لینک گروه:\n{invite_link}")
        except Exception as error:
            log_error("unban_get_link", error)
        await respond_and_cleanup(update, f"🔓 کاربر `{target_guid}` از بن خارج شد.")
    except Exception as error:
        log_error("unban_user", error)
        await respond_and_cleanup(update, "❌ خطا در خارج کردن کاربر از بن.")

def detach_game(chat_id, game):
    games = active_games.get(chat_id)
    if games is not None:
        games.pop(game.id, None)
        if not games:
            active_games.pop(chat_id, None)
    cancel_game_timers(game)
    start_message_index.pop((chat_id, game.start_msg_id), None)
    _db_delete_active_game(chat_id, game.id)

async def remove_game_by_id(chat_id, game_id, delete_banners=True):
    games = active_games.get(chat_id)
    if not games:
        return None
    game = games.pop(game_id, None)
    if game is None:
        return None
    cancel_game_timers(game)
    start_message_index.pop((chat_id, game.start_msg_id), None)
    if not games:
        active_games.pop(chat_id, None)
    _db_delete_active_game(chat_id, game_id)
    if delete_banners:
        await delete_messages_safe(chat_id, [game.start_msg_id])
    forwarded = game.forwarded_msg_id
    if forwarded is not None:
        await delete_messages_safe(TARGET_GROUP_GUID, [forwarded])
    return game

async def show_stats(update, match=None):
    await respond_and_cleanup(update, await generate_daily_stats_text(group_guid=update.object_guid))

async def show_total_stats(update, match=None):
    await respond_and_cleanup(update, await generate_total_stats_text(group_guid=update.object_guid))

async def show_user_stats(update, target_guid):
    await respond_and_cleanup(update, await generate_user_stats_text(target_guid, group_guid=update.object_guid))

async def help_handler(update, match=None):
    await send_message_safe(update.object_guid, HELP_TEXT, update.message_id)
    await delete_messages_safe(update.object_guid, [update.message_id])

async def pv_help_handler(update, match=None):
    await send_message_safe(update.object_guid, PV_HELP_TEXT, update.message_id)

async def list_games(update, match=None):
    chat_id = update.object_guid
    games = active_games.get(chat_id)
    if not games:
        await respond_and_cleanup(update, "📭 لیست بازی‌ها خالی است.")
        return
    now_ts = time.time()
    active = []
    for game in games.values():
        hours = (now_ts - game.start_ts) / 3600
        if hours >= AUTO_CLOSE_AFTER_HOURS:
            continue
        active.append((game, hours))
    if not active:
        await respond_and_cleanup(update, "📭 لیست بازی‌های فعال خالی است.")
        return
    active.sort(key=lambda x: x[0].id)
    lines = ["📋 لیست بازی‌های فعال:"]
    for game, hours in active:
        warning = "⚠️ " if hours >= WARNING_AFTER_HOURS else ""
        lines.append(
            f"🆔 شناسه بازی: `{game.id}` {warning}\n"
            f"🎭 سناریو: {game.scenario_caption}\n"
            f"🛠️ سازنده: {game.builder}\n"
            f"⏰ زمان استارت: {game.start_time}\n"
            f"⏳ مدت: {hours:.1f} ساعت\n"
            "➖➖➖➖➖➖➖➖"
        )
    await respond_and_cleanup(update, "\n".join(lines))

async def delete_specific_game(update, match):
    chat_id = update.object_guid
    game_id = f"{int(match.group(1).translate(DIGIT_TABLE)):02d}"
    game = await remove_game_by_id(chat_id, game_id)
    if game is None:
        await respond_and_cleanup(update, f"🔍 بازی با شناسه `{game_id}` یافت نشد.")
        return
    await respond_and_cleanup(update, f"✅ بازی `{game_id}` با موفقیت حذف شد.")

async def delete_all_games(update, match=None):
    chat_id = update.object_guid
    games = active_games.pop(chat_id, None)
    if not games:
        await respond_and_cleanup(update, "📭 هیچ بازی فعالی نیست.")
        return
    start_ids = []
    forward_ids = []
    for game in games.values():
        cancel_game_timers(game)
        start_message_index.pop((chat_id, game.start_msg_id), None)
        if game.start_msg_id is not None:
            start_ids.append(game.start_msg_id)
        if game.forwarded_msg_id is not None:
            forward_ids.append(game.forwarded_msg_id)
    _db_delete_all_active_games(chat_id)
    await delete_messages_safe(chat_id, start_ids)
    await delete_messages_safe(TARGET_GROUP_GUID, forward_ids)
    await respond_and_cleanup(update, "🧹 تمامی بازی‌ها حذف شدند.")

async def handle_stats_command(update, match):
    chat_id = update.object_guid
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    if reply_id:
        target_guid = None
        indexed = start_message_index.get((chat_id, reply_id))
        if indexed is not None:
            games = active_games.get(chat_id)
            if games:
                game = games.get(indexed)
                if game is not None:
                    target_guid = game.creator_guid
        if not target_guid:
            target_guid = await get_reply_author_guid(update)
        if target_guid:
            await show_user_stats(update, target_guid)
            return
    parts = match.string.split(maxsplit=1)
    second = first_word(parts[1]) if len(parts) > 1 else ""
    if second in TOTAL_STATS_WORDS:
        await show_total_stats(update)
    else:
        await show_stats(update)

def _cancel_old_banner(chat_id, user_guid):
    old_banner = pending_banners.get((chat_id, user_guid))
    if old_banner is None:
        return
    handle = old_banner.expire_handle
    if handle is not None:
        handle.cancel()
    old_task = old_banner.download_task
    if old_task is not None and not old_task.done():
        old_task.cancel()
    old_preview = old_banner.preview_msg_id
    if old_preview is not None:
        pending_by_preview.pop((chat_id, old_preview), None)
    to_delete = _delete_extra(old_banner, [old_preview])
    spawn(delete_messages_safe(old_banner.chat_id, to_delete))
    _db_delete_pending_start(chat_id, user_guid)

def _cancel_old_end(chat_id, user_guid):
    old_end = pending_ends.get((chat_id, user_guid))
    if old_end is None:
        return
    handle = old_end.expire_handle
    if handle is not None:
        handle.cancel()
    old_task = old_end.download_task
    if old_task is not None and not old_task.done():
        old_task.cancel()
    old_preview = old_end.preview_msg_id
    if old_preview is not None:
        pending_end_by_preview.pop((chat_id, old_preview), None)
    to_delete = _delete_extra(old_end, [old_preview])
    spawn(delete_messages_safe(old_end.chat_id, to_delete))
    _db_delete_pending_end(chat_id, user_guid)

def _is_persian(text):
    return any("\u0600" <= c <= "\u06FF" or c == "\u200c" for c in text)

def _valid_builder_name(text):
    return not any(c in text for c in "\n\r`[]()=")

async def add_builder(update, match):
    global NEXT_BUILDER_ID
    fa = match.group(1).strip()
    en = match.group(2).strip()
    if not fa or not en:
        return
    if not _valid_builder_name(fa) or not _valid_builder_name(en):
        await respond_and_cleanup(update, "⚠️ نام نباید شامل کاراکترهای خاص باشد.")
        return
    if _is_persian(en):
        await respond_and_cleanup(update, "⚠️ نام انگلیسی نباید حروف فارسی داشته باشد.")
        return
    if fa in NAME_MAP:
        await respond_and_cleanup(update, f"⚠️ سازنده «{fa}» از قبل وجود دارد.")
        return
    bid = NEXT_BUILDER_ID
    NEXT_BUILDER_ID += 1
    NAME_MAP[fa] = en
    NAME_ID_MAP[bid] = fa
    rebuild_name_index()
    _builder_lower_map[en.lower()] = en
    normalize_builder_name_cached.cache_clear()
    _db_enqueue((4, bid, fa, en))
    await respond_and_cleanup(update, f"✅ سازنده «{fa}» با شناسه #{bid} → «{en}» اضافه شد.")

async def remove_builder(update, match):
    bid = int(match.group(1).translate(DIGIT_TABLE))
    fa = NAME_ID_MAP.get(bid)
    if fa is None:
        await respond_and_cleanup(update, f"⚠️ سازنده با شناسه #{bid} یافت نشد.")
        return
    en = NAME_MAP.get(fa)
    if en:
        _builder_lower_map.pop(en.lower(), None)
    del NAME_MAP[fa]
    del NAME_ID_MAP[bid]
    rebuild_name_index()
    normalize_builder_name_cached.cache_clear()
    _db_enqueue((5, bid))
    await respond_and_cleanup(update, f"❌ سازنده «{fa}» (#{bid}) حذف شد.")

async def list_builders(update, match=None):
    if not NAME_ID_MAP:
        await respond_and_cleanup(update, "📭 لیست سازنده‌ها خالی است.")
        return
    lines = ["📋 لیست سازنده‌ها:"]
    for bid in sorted(NAME_ID_MAP.keys()):
        fa = NAME_ID_MAP[bid]
        en = NAME_MAP.get(fa, "")
        lines.append(f"`#{bid}` {fa} → {en}")
    text = "\n".join(lines)
    if len(text) > 3500:
        text = text[:3500] + "\n… (ادامه کوتاه شد)"
    await respond_and_cleanup(update, text)

async def delete_builder_stats(update, match):
    idx = int(match.group(1).translate(DIGIT_TABLE))
    ranking = _sorted_builder_ranking()
    if not ranking:
        await respond_and_cleanup(update, "📭 آماری برای حذف وجود ندارد.")
        return
    if idx < 1 or idx > len(ranking):
        await respond_and_cleanup(update, f"⚠️ شماره باید بین ۱ تا {len(ranking)} باشد.")
        return
    name = ranking[idx - 1]
    removed = game_stats["builder_stats"].pop(name, 0)
    game_stats["daily_builder_stats"].pop(name, 0)
    for gs in group_game_stats.values():
        gs["builder_stats"].pop(name, None)
        gs["daily_builder_stats"].pop(name, None)
    if USE_DATABASE:
        _db_enqueue((6, name))
    await respond_and_cleanup(update, f"❌ سازنده «{name}» با {removed} بازی از آمار حذف شد.")

async def merge_builder(update, match):
    src_arg = match.group(1).strip()
    dst_arg = match.group(2).strip()
    ranking = _sorted_builder_ranking()
    def _resolve(arg):
        if arg.isdigit():
            idx = int(arg)
            if 1 <= idx <= len(ranking):
                return ranking[idx - 1]
            return None
        return arg
    src = _resolve(src_arg)
    dst = _resolve(dst_arg)
    if src is None or dst is None:
        await respond_and_cleanup(update, f"⚠️ شماره باید بین ۱ تا {len(ranking)} باشد.")
        return
    if not src or not dst or src == dst:
        await respond_and_cleanup(update, "⚠️ نام‌ها باید متفاوت و معتبر باشند.")
        return
    src_count = game_stats["builder_stats"].get(src, 0)
    if not src_count:
        await respond_and_cleanup(update, f"⚠️ سازنده «{src}» در آمار نیست.")
        return
    daily_src = game_stats["daily_builder_stats"].pop(src, 0)
    game_stats["builder_stats"].pop(src, None)
    game_stats["builder_stats"][dst] = game_stats["builder_stats"].get(dst, 0) + src_count
    if daily_src:
        game_stats["daily_builder_stats"][dst] = game_stats["daily_builder_stats"].get(dst, 0) + daily_src
    for gs in group_game_stats.values():
        c = gs["builder_stats"].pop(src, 0)
        if c:
            gs["builder_stats"][dst] = gs["builder_stats"].get(dst, 0) + c
        dc = gs["daily_builder_stats"].pop(src, 0)
        if dc:
            gs["daily_builder_stats"][dst] = gs["daily_builder_stats"].get(dst, 0) + dc
    if USE_DATABASE:
        _db_enqueue((7, src, dst, src_count, daily_src))
    await respond_and_cleanup(
        update,
        f"🔀 «{src}» ({src_count} بازی) در «{dst}» ادغام شد.\n"
        f"مجموع جدید «{dst}»: {game_stats['builder_stats'][dst]} بازی",
    )

async def delete_scenario_stats(update, match):
    idx = int(match.group(1).translate(DIGIT_TABLE))
    ranking = _sorted_scenario_ranking()
    if not ranking:
        await respond_and_cleanup(update, "📭 آماری برای حذف وجود ندارد.")
        return
    if idx < 1 or idx > len(ranking):
        await respond_and_cleanup(update, f"⚠️ شماره باید بین ۱ تا {len(ranking)} باشد.")
        return
    name = ranking[idx - 1]
    removed = game_stats["scenario_stats"].pop(name, 0)
    game_stats["daily_scenario_stats"].pop(name, 0)
    for gs in group_game_stats.values():
        gs["scenario_stats"].pop(name, None)
        gs["daily_scenario_stats"].pop(name, None)
    if USE_DATABASE:
        _db_enqueue((8, name))
    await respond_and_cleanup(update, f"❌ سناریو «{name}» با {removed} بازی از آمار حذف شد.")

async def merge_scenario(update, match):
    src_arg = match.group(1).strip()
    dst_arg = match.group(2).strip()
    ranking = _sorted_scenario_ranking()
    def _resolve(arg):
        if arg.isdigit():
            idx = int(arg)
            if 1 <= idx <= len(ranking):
                return ranking[idx - 1]
            return None
        return arg
    src = _resolve(src_arg)
    dst = _resolve(dst_arg)
    if src is None or dst is None:
        await respond_and_cleanup(update, f"⚠️ شماره باید بین ۱ تا {len(ranking)} باشد.")
        return
    if not src or not dst or src == dst:
        await respond_and_cleanup(update, "⚠️ نام‌ها باید متفاوت و معتبر باشند.")
        return
    src_count = game_stats["scenario_stats"].get(src, 0)
    if not src_count:
        await respond_and_cleanup(update, f"⚠️ سناریو «{src}» در آمار نیست.")
        return
    daily_src = game_stats["daily_scenario_stats"].pop(src, 0)
    game_stats["scenario_stats"].pop(src, None)
    game_stats["scenario_stats"][dst] = game_stats["scenario_stats"].get(dst, 0) + src_count
    if daily_src:
        game_stats["daily_scenario_stats"][dst] = game_stats["daily_scenario_stats"].get(dst, 0) + daily_src
    for gs in group_game_stats.values():
        c = gs["scenario_stats"].pop(src, 0)
        if c:
            gs["scenario_stats"][dst] = gs["scenario_stats"].get(dst, 0) + c
        dc = gs["daily_scenario_stats"].pop(src, 0)
        if dc:
            gs["daily_scenario_stats"][dst] = gs["daily_scenario_stats"].get(dst, 0) + dc
    if USE_DATABASE:
        _db_enqueue((9, src, dst, src_count, daily_src))
    await respond_and_cleanup(
        update,
        f"🔀 سناریو «{src}» ({src_count} بازی) در «{dst}» ادغام شد.\n"
        f"مجموع جدید «{dst}»: {game_stats['scenario_stats'][dst]} بازی",
    )

async def process_start(update, match):
    chat_id = update.object_guid
    user_guid = update.author_guid or ""
    download_task = None
    try:
        scenario_part = match.group(1).strip()
        builder_fa = match.group(2).strip()
        should_forward = match.group(3) is not None
        scenario_caption = _build_scenario_caption(scenario_part)
        builder_en, corrected_name = normalize_builder_name(builder_fa)
        signature = _start_signature(scenario_caption, builder_en, should_forward)
        if _has_pending_start_signature(signature):
            await respond_and_cleanup(
                update,
                "⚠️ پیش‌نمایشی با همین اطلاعات در انتظار تأیید است. لطفاً تا پایان مهلت صبر کنید.",
            )
            return
        message = update.message
        file_inline = getattr(message, "file_inline", None)
        if file_inline is None:
            return
        download_task = asyncio.create_task(bot.download(file_inline))
        download_task.add_done_callback(_silent_done)
        now = get_shamsi_now()
        caption = (
            f"🌱بِه نامِ خوبی راستی و پاکی 🌱\n\n"
            f"🧑‍💻سازنده دک: ✺ DoN 𖤍 {builder_en}✺\n\n"
            f"📜سناریو: {scenario_caption}\n\n"
            f"⏱︎ساعت شروع : {now}\n\n"
            f"🔖برای عضویت و ارتباط با لیدر گروه:\n\n@Don55555\n\n"
            f"𒆜ادب احترام میاره❥︎احترام اعتبار𒆜"
        )
        correction_note = ""
        if corrected_name:
            correction_note = f"\n\n⚠️ نام '{builder_fa}' به '{corrected_name}' اصلاح شد."
        file_meta = _collect_file_meta(file_inline)
        _cancel_old_banner(chat_id, user_guid)
        banner_data = BannerData(
            chat_id, file_inline, download_task, caption, file_meta,
            should_forward, scenario_caption, builder_en, now, user_guid, builder_fa, update.message_id,
        )
        banner_data.signature = signature
        banner_data.allowed_users = frozenset({user_guid}) if user_guid else frozenset()
        pending_banners[(chat_id, user_guid)] = banner_data
        expire_secs = get_pending_expire_seconds()
        preview_text = (
            f"⚠️ پیش‌نمایش بنر{correction_note}\n\n{caption}\n\n"
            f"⏳ مدت اعتبار: {expire_secs} ثانیه\n"
            "آیا اطلاعات صحیح است؟\n"
            "✅ برای تایید کلمه بله را ریپلای کنید.\n"
            "❌ برای رد کردن کلمه نه را ریپلای کنید."
        )
        preview_msg = await bot.send_message(object_guid=chat_id, text=preview_text, reply_to_message_id=update.message_id)
        preview_msg_id = getattr(preview_msg, "message_id", None)
        if preview_msg_id is None:
            preview_msg_id = extract_message_id(preview_msg)
        if preview_msg_id is None:
            pending_banners.pop((chat_id, user_guid), None)
            if not download_task.done():
                download_task.cancel()
            return
        banner_data.preview_msg_id = preview_msg_id
        pending_by_preview[(chat_id, preview_msg_id)] = user_guid
        banner_data.expire_handle = asyncio.get_running_loop().call_later(
            expire_secs, expire_pending, chat_id, user_guid, preview_msg_id,
        )
        _db_save_pending_start(chat_id, user_guid, banner_data)
    except Exception as error:
        if download_task is not None and not download_task.done():
            download_task.cancel()
        pending_banners.pop((chat_id, user_guid), None)
        log_error("process_start", error)

async def confirm_banner(update, banner, preview_msg_id):
    raw = banner.photo_raw
    if raw is None:
        task = banner.download_task
        if task is not None:
            raw = await task
            banner.photo_raw = raw
        else:
            raw = await bot.download(banner.file_inline)
    sent = await bot.send_photo(object_guid=banner.chat_id, photo=raw, caption=banner.caption, **banner.file_meta)
    sent_msg_id = getattr(sent, "message_id", None)
    if sent_msg_id is None:
        sent_msg_id = extract_message_id(sent)
    chat_id = banner.chat_id
    games = active_games.setdefault(chat_id, {})
    game_id = find_available_game_id(games)
    loop = asyncio.get_running_loop()
    game = Game(
        game_id, sent_msg_id, banner.scenario_caption, banner.builder_en,
        banner.creator_guid, banner.should_forward, banner.now, time.time(),
    )
    games[game_id] = game
    if sent_msg_id is not None:
        start_message_index[(chat_id, sent_msg_id)] = game_id
    game.warn_handle = loop.call_later(WARNING_AFTER_HOURS * 3600, _game_warning, chat_id, game_id)
    game.close_handle = loop.call_later(AUTO_CLOSE_AFTER_HOURS * 3600, _game_close, chat_id, game_id)
    allowed = getattr(banner, "allowed_users", None) or frozenset({banner.creator_guid})
    update_stats_multi(banner.builder_en, banner.scenario_caption, list(allowed), group_guid=chat_id)
    _db_save_active_game(game, chat_id)
    if banner.should_forward and sent_msg_id is not None:
        get_forward_queue().put_nowait({
            "from_guid": chat_id, "message_id": sent_msg_id,
            "chat_id": chat_id, "game_id": game_id,
        })
    to_delete = _delete_extra(banner, [preview_msg_id, update.message_id])
    spawn(delete_messages_safe(chat_id, to_delete))
    _db_delete_pending_start(chat_id, banner.creator_guid)

async def reject_banner(update, banner, preview_msg_id):
    await send_message_safe(banner.chat_id, "♻️ بنر رد شد.", update.message_id)
    to_delete = _delete_extra(banner, [preview_msg_id, update.message_id])
    spawn(delete_messages_safe(banner.chat_id, to_delete))
    _db_delete_pending_start(banner.chat_id, banner.creator_guid)

async def confirm_end(update, end_data, preview_msg_id):
    raw = end_data.photo_raw
    if raw is None:
        task = end_data.download_task
        if task is not None:
            raw = await task
            end_data.photo_raw = raw
        else:
            raw = await bot.download(end_data.file_inline)
    chat_id = end_data.chat_id
    game_id = end_data.game_id
    games = active_games.get(chat_id)
    if not games:
        await respond_and_cleanup(update, "📭 بازی یافت نشد.")
        return
    game = games.get(game_id)
    if game is None:
        await respond_and_cleanup(update, "📭 بازی یافت نشد.")
        return
    sent_end = await bot.send_photo(
        object_guid=chat_id, photo=raw, caption=end_data.caption,
        reply_to_message_id=game.start_msg_id, **end_data.file_meta,
    )
    sent_end_id = getattr(sent_end, "message_id", None)
    if sent_end_id is None:
        sent_end_id = extract_message_id(sent_end)
    detach_game(chat_id, game)
    if end_data.should_forward and sent_end_id is not None:
        get_forward_queue().put_nowait({"from_guid": chat_id, "message_id": sent_end_id})
    to_delete = _delete_extra(end_data, [preview_msg_id, update.message_id])
    spawn(delete_messages_safe(chat_id, to_delete))
    _db_delete_pending_end(chat_id, end_data.creator_guid)

async def reject_end(update, end_data, preview_msg_id):
    await send_message_safe(end_data.chat_id, "♻️ بنر پایان رد شد.", update.message_id)
    to_delete = _delete_extra(end_data, [preview_msg_id, update.message_id])
    spawn(delete_messages_safe(end_data.chat_id, to_delete))
    _db_delete_pending_end(end_data.chat_id, end_data.creator_guid)

async def process_confirmation(update, reply_id, word):
    chat_id = update.object_guid
    key = (chat_id, reply_id)
    if key in pending_by_preview:
        target_user_guid = pending_by_preview[key]
        if key in processing_previews:
            return
        processing_previews.add(key)
        banner = None
        try:
            banner = pending_banners.get((chat_id, target_user_guid))
            if banner is None or banner.preview_msg_id != reply_id:
                pending_by_preview.pop(key, None)
                return
            allowed = getattr(banner, "allowed_users", None) or frozenset({target_user_guid})
            author = update.author_guid or ""
            if author not in allowed:
                await respond_and_cleanup(update, "❌ فقط فرستنده عکس یا ریپلای‌زننده اصلی می‌تواند تأیید یا رد کند.")
                return
            handle = banner.expire_handle
            if handle is not None:
                handle.cancel()
            if word in CONFIRM_WORDS:
                await confirm_banner(update, banner, reply_id)
            else:
                task = banner.download_task
                if task is not None and not task.done():
                    task.cancel()
                await reject_banner(update, banner, reply_id)
            pending_banners.pop((chat_id, target_user_guid), None)
            pending_by_preview.pop(key, None)
        except Exception as error:
            pending_banners.pop((chat_id, target_user_guid), None)
            pending_by_preview.pop(key, None)
            if banner is not None:
                task = banner.download_task
                if task is not None and not task.done():
                    task.cancel()
            log_error("process_confirmation", error)
            await respond_and_cleanup(update, "❌ خطا در پردازش بنر.")
        finally:
            processing_previews.discard(key)
    elif key in pending_end_by_preview:
        await process_end_confirmation(update, reply_id, word)

async def process_end_confirmation(update, reply_id, word):
    chat_id = update.object_guid
    key = (chat_id, reply_id)
    target_user_guid = pending_end_by_preview.get(key)
    if target_user_guid is None:
        return
    if key in processing_previews:
        return
    processing_previews.add(key)
    end_data = None
    try:
        end_data = pending_ends.get((chat_id, target_user_guid))
        if end_data is None or end_data.preview_msg_id != reply_id:
            pending_end_by_preview.pop(key, None)
            return
        allowed = getattr(end_data, "allowed_users", None) or frozenset({target_user_guid})
        author = update.author_guid or ""
        if author not in allowed:
            await respond_and_cleanup(update, "❌ فقط فرستنده عکس یا ریپلای‌زننده اصلی می‌تواند تأیید یا رد کند.")
            return
        handle = end_data.expire_handle
        if handle is not None:
            handle.cancel()
        if word in CONFIRM_WORDS:
            await confirm_end(update, end_data, reply_id)
        else:
            task = end_data.download_task
            if task is not None and not task.done():
                task.cancel()
            await reject_end(update, end_data, reply_id)
        pending_ends.pop((chat_id, target_user_guid), None)
        pending_end_by_preview.pop(key, None)
    except Exception as error:
        pending_ends.pop((chat_id, target_user_guid), None)
        pending_end_by_preview.pop(key, None)
        if end_data is not None:
            task = end_data.download_task
            if task is not None and not task.done():
                task.cancel()
        log_error("process_end_confirmation", error)
        await respond_and_cleanup(update, "❌ خطا در پردازش بنر پایان.")
    finally:
        processing_previews.discard(key)

async def process_end(update, match):
    chat_id = update.object_guid
    user_guid = update.author_guid or ""
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    download_task = None
    try:
        winner = match.group(1).strip()
        should_forward = match.group(2) is not None
        games = active_games.get(chat_id)
        if not games:
            await respond_and_cleanup(update, "📭 بازی فعالی ثبت نشده است.")
            return
        game = None
        if reply_id:
            indexed = start_message_index.get((chat_id, reply_id))
            if indexed is not None:
                game = games.get(indexed)
        if game is None and reply_id is None:
            game = next(iter(games.values()), None)
        if game is None:
            await respond_and_cleanup(update, "🔍 بازی مرتبط با این ریپلای یافت نشد.")
            return
        signature = _end_signature(game.id, winner, should_forward)
        if _has_pending_end_signature(signature):
            await respond_and_cleanup(
                update,
                "⚠️ پیش‌نمایش پایانی با همین اطلاعات در انتظار تأیید است. لطفاً تا پایان مهلت صبر کنید.",
            )
            return
        file_inline = getattr(message, "file_inline", None)
        if file_inline is None:
            return
        download_task = asyncio.create_task(bot.download(file_inline))
        download_task.add_done_callback(_silent_done)
        now = get_shamsi_now()
        caption = (
            f"🏆🏆🏆🏆🏆🏆🏆🏆\n\n"
            f"🎞سناریو: {game.scenario_caption}\n\n"
            f"🧑‍💻سازنده لابی: ✺DσN 𖤍 {game.builder}✺\n\n"
            f"🥇برنده : {winner} ➪ 🏆\n\n"
            f"⏱︎ساعت پایان : {now}\n\n"
            f"مافیا های زندگیت رو بشناس 🔥🔥🔥\n\n"
            f"🔖عضویت و ارتباط با لیدر گروه:\n\n@DoN55555\n\n"
            f"𒆜ادب احترام میاره❥︎احترام اعتبار𒆜"
        )
        file_meta = _collect_file_meta(file_inline)
        _cancel_old_end(chat_id, user_guid)
        end_data = EndData(
            chat_id, game.id, file_inline, download_task, caption, file_meta,
            should_forward, winner, now, user_guid, update.message_id,
        )
        end_data.signature = signature
        end_data.allowed_users = frozenset({user_guid}) if user_guid else frozenset()
        pending_ends[(chat_id, user_guid)] = end_data
        expire_secs = get_pending_expire_seconds()
        preview_text = (
            f"⚠️ پیش‌نمایش بنر پایان\n\n{caption}\n\n"
            f"⏳ مدت اعتبار: {expire_secs} ثانیه\n"
            "آیا اطلاعات صحیح است؟\n"
            "✅ برای تایید کلمه بله را ریپلای کنید.\n"
            "❌ برای رد کردن کلمه نه را ریپلای کنید."
        )
        preview_msg = await bot.send_message(object_guid=chat_id, text=preview_text, reply_to_message_id=update.message_id)
        preview_msg_id = getattr(preview_msg, "message_id", None)
        if preview_msg_id is None:
            preview_msg_id = extract_message_id(preview_msg)
        if preview_msg_id is None:
            pending_ends.pop((chat_id, user_guid), None)
            if not download_task.done():
                download_task.cancel()
            return
        end_data.preview_msg_id = preview_msg_id
        pending_end_by_preview[(chat_id, preview_msg_id)] = user_guid
        end_data.expire_handle = asyncio.get_running_loop().call_later(
            expire_secs, expire_pending_end, chat_id, user_guid, preview_msg_id,
        )
        _db_save_pending_end(chat_id, user_guid, end_data)
    except Exception as error:
        if download_task is not None and not download_task.done():
            download_task.cancel()
        pending_ends.pop((chat_id, user_guid), None)
        log_error("process_end", error)

async def cmd_add_subscription(update, match):
    if update.author_guid != MAIN_ADMIN_GUID:
        await respond_and_cleanup(update, "⛔ این دستور فقط برای سازنده اصلی است.")
        return
    chat_guid = update.object_guid
    if not chat_guid.startswith("g"):
        await respond_and_cleanup(update, "⚠️ این دستور فقط در گروه قابل استفاده است.")
        return
    if chat_guid == BROADCAST_GROUP_GUID:
        await respond_and_cleanup(update, "⚠️ گروه پخش نیازی به اشتراک ندارد.")
        return
    date_str = match.group(1).translate(DIGIT_TABLE)
    end_date = _parse_shamsi_date(date_str)
    if end_date is None:
        await respond_and_cleanup(update, "⚠️ تاریخ معتبر نیست. فرمت: 1405/07/11")
        return
    normalized = end_date.strftime("%Y/%m/%d")
    days = (end_date - get_shamsi_today_obj()).days
    if days <= 0:
        await respond_and_cleanup(
            update,
            f"⚠️ تاریخ {normalized} گذشته یا امروز است. برای فعال‌سازی، تاریخ آینده وارد کنید.",
        )
        return
    set_group_subscription(chat_guid, normalized)
    await respond_and_cleanup(
        update,
        f"✅ اشتراک گروه تا {normalized} فعال شد.\n📅 مدت باقی‌مانده: {days} روز",
    )

async def cmd_reduce_subscription(update, match):
    if update.author_guid != MAIN_ADMIN_GUID:
        await respond_and_cleanup(update, "⛔ این دستور فقط برای سازنده اصلی است.")
        return
    chat_guid = update.object_guid
    if not chat_guid.startswith("g"):
        await respond_and_cleanup(update, "⚠️ این دستور فقط در گروه قابل استفاده است.")
        return
    if chat_guid == BROADCAST_GROUP_GUID:
        await respond_and_cleanup(update, "⚠️ گروه پخش نیازی به اشتراک ندارد.")
        return
    if not group_subscriptions.get(chat_guid):
        await respond_and_cleanup(update, "⚠️ این گروه اشتراک ندارد.")
        return
    date_str = match.group(1).translate(DIGIT_TABLE)
    end_date = _parse_shamsi_date(date_str)
    if end_date is None:
        await respond_and_cleanup(update, "⚠️ تاریخ معتبر نیست. فرمت: 1405/07/11")
        return
    normalized = end_date.strftime("%Y/%m/%d")
    days = (end_date - get_shamsi_today_obj()).days
    if days <= 0:
        clear_group_subscription(chat_guid)
        await respond_and_cleanup(
            update,
            f"📉 اشتراک گروه به تاریخ {normalized} کاهش یافت که منقضی است.\n"
            f"🛑 اشتراک گروه کاملاً لغو شد.",
        )
        return
    set_group_subscription(chat_guid, normalized)
    await respond_and_cleanup(
        update,
        f"📉 اشتراک گروه تا {normalized} کاهش یافت.\n📅 مدت باقی‌مانده: {days} روز",
    )

async def cmd_subscription_status(update, match=None):
    if update.author_guid != MAIN_ADMIN_GUID:
        await respond_and_cleanup(update, "⛔ این دستور فقط برای سازنده اصلی است.")
        return
    chat_guid = update.object_guid
    if not chat_guid.startswith("g"):
        await respond_and_cleanup(update, "⚠️ این دستور فقط در گروه قابل استفاده است.")
        return
    if chat_guid == BROADCAST_GROUP_GUID:
        await respond_and_cleanup(update, "📊 وضعیت گروه پخش\n\n✅ این گروه نیازی به اشتراک ندارد و همیشه فعال است.")
        return
    end_date = group_subscriptions.get(chat_guid)
    if not end_date:
        await respond_and_cleanup(update, "📊 وضعیت اشتراک گروه\n\n❌ این گروه اشتراک فعال ندارد.")
        return
    days = (end_date - get_shamsi_today_obj()).days
    if days <= 0:
        clear_group_subscription(chat_guid)
        await respond_and_cleanup(update, "📊 وضعیت اشتراک گروه\n\n❌ این گروه اشتراک فعال ندارد.")
        return
    end_str = end_date.strftime("%Y/%m/%d")
    await respond_and_cleanup(
        update,
        f"📊 وضعیت اشتراک گروه\n\n"
        f"📅 تاریخ پایان: {end_str}\n"
        f"✅ اشتراک فعال است.\n"
        f"⏳ باقی‌مانده: {days} روز",
    )

async def cmd_cancel_subscription(update, match=None):
    if update.author_guid != MAIN_ADMIN_GUID:
        await respond_and_cleanup(update, "⛔ این دستور فقط برای سازنده اصلی است.")
        return
    chat_guid = update.object_guid
    if not chat_guid.startswith("g"):
        await respond_and_cleanup(update, "⚠️ این دستور فقط در گروه قابل استفاده است.")
        return
    if chat_guid == BROADCAST_GROUP_GUID:
        await respond_and_cleanup(update, "⚠️ گروه پخش نیازی به اشتراک ندارد.")
        return
    if not group_subscriptions.get(chat_guid):
        await respond_and_cleanup(update, "⚠️ این گروه اشتراک فعال ندارد.")
        return
    clear_group_subscription(chat_guid)
    await respond_and_cleanup(
        update,
        "🛑 اشتراک گروه لغو شد. ربات دیگر در این گروه فعال نیست و فقط سازنده اصلی می‌تواند دستور بدهد.",
    )

async def pv_list_groups(update, match=None):
    global _last_group_display, _last_group_display_saved_at
    if update.author_guid != MAIN_ADMIN_GUID:
        return
    await _sync_groups_from_api()
    await _refresh_all_group_infos()
    if not bot_groups:
        await respond_and_cleanup(update, "📭 هیچ گروهی در لیست نیست.")
        return
    ordered = sorted(bot_groups.items(),
                     key=lambda x: (x[1].get("title", "") or "") + x[0])
    _last_group_display = [(guid, {
        "title": info.get("title", ""),
        "member_count": info.get("member_count", 0),
    }) for guid, info in ordered]
    _last_group_display_saved_at = get_shamsi_now()
    _persist_group_display()
    lines = [f"📋 لیست گروه‌های ربات ({len(_last_group_display)} گروه)\n"]
    lines.append(f"🕐 آخرین بروزرسانی: {_last_group_display_saved_at}\n")
    for idx, (guid, info) in enumerate(_last_group_display, 1):
        title = info.get("title") or "بدون نام"
        count = info.get("member_count", 0)
        if guid == BROADCAST_GROUP_GUID:
            sub_text = "📢 گروه پخش"
        else:
            sub_days = days_remaining_subscription(guid)
            if sub_days is None or sub_days <= 0:
                sub_text = "❌ بدون اشتراک"
            else:
                sub_text = f"✅ {sub_days} روز مانده"
        lines.append(
            f"{idx}. {title}\n"
            f"   👥 {count} عضو\n"
            f"   💎 {sub_text}\n"
            f"   🆔 `{guid}`\n"
        )
    lines.append("\n📊 آمار سراسری ربات:")
    lines.append(f"🎮 کل بازی‌ها: {game_stats['total_games']}")
    lines.append(f"📈 بازی‌های امروز: {game_stats['daily_games']}")
    text = "\n".join(lines)
    if len(text) > 3500:
        text = text[:3500] + "\n… (ادامه کوتاه شد)"
    await respond_and_cleanup(update, text)

async def pv_add_group(update, link):
    if update.author_guid != MAIN_ADMIN_GUID:
        return
    link = (link or "").strip()
    if not link:
        await send_message_safe(update.object_guid, "⚠️ لینک خالیه")
        return
    result, error = await _join_group_by_link(link)
    if error:
        await send_message_safe(update.object_guid, error)
        return
    await send_message_safe(
        update.object_guid,
        f"✅ به گروه جوین شدیم.\n"
        f"📛 نام: {result['title']}\n"
        f"👥 اعضا: {result['member_count']}\n"
        f"🆔 `{result['guid']}`\n\n"
        f"برای فعال‌سازی، دستور «افزایش اشتراک YYYY/MM/DD» را در خود گروه بفرستید.\n\n"
        f"ℹ️ برای دیدن لیست بروز شده، «مدیریت گروه ها» رو بزن.",
    )

async def pv_leave_group(update, match):
    if update.author_guid != MAIN_ADMIN_GUID:
        return
    idx = int(match.group(1).translate(DIGIT_TABLE))
    if not _last_group_display:
        await respond_and_cleanup(
            update,
            "⚠️ لیست گروه‌ها هنوز ذخیره نشده.\n"
            "اول دستور «مدیریت گروه ها» رو بزن تا لیست ساخته بشه.",
        )
        return
    if idx < 1 or idx > len(_last_group_display):
        await respond_and_cleanup(
            update,
            f"⚠️ شماره باید بین ۱ تا {len(_last_group_display)} باشه.\n"
            f"اگه لیست قدیمیه، دوباره «مدیریت گروه ها» رو بزن.",
        )
        return
    guid, info = _last_group_display[idx - 1]
    title = info.get("title") or guid
    logger.info("pv_leave_group: idx=%d guid=%s title=%s", idx, guid, title)
    ok = await _leave_group_by_guid(guid)
    if not ok:
        await respond_and_cleanup(update, f"❌ خطا در لفت دادن گروه «{title}».")
        return
    await respond_and_cleanup(
        update,
        f"✅ از گروه «{title}» لفت دادیم.\n"
        f"🆔 `{guid}`\n\n"
        f"ℹ️ لیست ذخیره‌شده دست نخورده. برای آپدیت، دوباره «مدیریت گروه ها» رو بزن.",
    )

async def backup_database():
    logger.info("🔄 backup_database اجرا شد")
    if not USE_DATABASE or not os.path.exists(DATABASE_PATH):
        logger.warning("⛔ بکاپ رد شد: شرایط برقرار نیست")
        return
    backup_path = DATABASE_PATH + ".backup"
    def _perform_backup():
        if os.path.exists(backup_path):
            os.remove(backup_path)
        src = sqlite3.connect(DATABASE_PATH, timeout=10)
        src.execute("PRAGMA busy_timeout=10000")
        dst = sqlite3.connect(backup_path)
        with dst:
            src.backup(dst)
        src.close()
        dst.close()
    try:
        await asyncio.to_thread(_perform_backup)
        await bot.send_document(
            object_guid="me",
            document=backup_path,
            caption=f"📦 بکاپ خودکار دیتابیس - {get_shamsi_now()}",
        )
        if os.path.exists(backup_path):
            os.remove(backup_path)
    except Exception as e:
        logger.error("❌ خطا در بکاپ: %s", e, exc_info=True)
        if os.path.exists(backup_path):
            try:
                os.remove(backup_path)
            except Exception:
                pass

def _parse_backup_time():
    try:
        hour, minute = map(int, BACKUP_TIME.split(":"))
        if not (0 <= hour <= 23 and 0 <= minute <= 59):
            raise ValueError
    except ValueError:
        hour, minute = 23, 59
    return hour, minute

async def _backup_loop():
    while True:
        now = datetime.now(TEHRAN_TZ)
        hour, minute = _parse_backup_time()
        target = now.replace(hour=hour, minute=minute, second=0, microsecond=0)
        if target <= now:
            target += timedelta(days=1)
        await asyncio.sleep((target - now).total_seconds())
        try:
            await backup_database()
        except Exception as error:
            log_error("backup_loop", error)

def start_backup_task():
    global _backup_task
    if _backup_task is not None:
        _backup_task.cancel()
    _backup_task = spawn(_backup_loop())

async def set_backup_time(update, match):
    global BACKUP_TIME
    time_str = match.group(1).translate(DIGIT_TABLE)
    try:
        hour, minute = map(int, time_str.split(":"))
        if not (0 <= hour <= 23 and 0 <= minute <= 59):
            raise ValueError
    except ValueError:
        await respond_and_cleanup(update, "⚠️ ساعت معتبر نیست. لطفاً از فرمت HH:MM استفاده کنید.")
        return
    BACKUP_TIME = f"{hour:02d}:{minute:02d}"
    _db_enqueue((30, "backup_time", BACKUP_TIME))
    start_backup_task()
    await respond_and_cleanup(update, f"📦 زمان بکاپ خودکار روی ساعت {BACKUP_TIME} تنظیم شد.")

def _shutdown_after_delay():
    logger.warning("⏳ SHUTDOWN_AFTER_MINUTES reached – shutting down gracefully")
    try:
        if DB_CONNECTION is not None:
            DB_CONNECTION.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            DB_CONNECTION.commit()
    except Exception as error:
        log_error("shutdown_checkpoint", error)
    try:
        os.kill(os.getpid(), signal.SIGTERM)
    except Exception:
        pass

def schedule_shutdown():
    global SHUTDOWN_HANDLE
    if SHUTDOWN_HANDLE is not None:
        SHUTDOWN_HANDLE.cancel()
    delay = SHUTDOWN_AFTER_MINUTES * 60
    SHUTDOWN_HANDLE = asyncio.get_running_loop().call_later(delay, _shutdown_after_delay)
    logger.info("⏰ Scheduled shutdown after %d minutes", SHUTDOWN_AFTER_MINUTES)

def _handle_sigterm(*_):
    logger.warning("SIGTERM received – checkpointing DB…")
    if DB_CONNECTION is not None:
        try:
            DB_CONNECTION.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            DB_CONNECTION.commit()
        except Exception:
            pass
    raise SystemExit(0)

text_router.route(STOP_REGEX, admin_stop, main_admin_only=True)
text_router.route(START_BOT_REGEX, admin_start, main_admin_only=True)
text_router.route(ADD_SUB_REGEX, cmd_add_subscription, main_admin_only=True)
text_router.route(REDUCE_SUB_REGEX, cmd_reduce_subscription, main_admin_only=True)
text_router.route(CANCEL_SUB_REGEX, cmd_cancel_subscription, main_admin_only=True)
text_router.route(SUB_STATUS_REGEX, cmd_subscription_status, main_admin_only=True)
text_router.route(ADD_ADMIN_REGEX, add_admin, main_admin_only=True)
text_router.route(REMOVE_ADMIN_REGEX, remove_admin, main_admin_only=True)
text_router.route(ADD_SUPER_ADMIN_REGEX, add_super_admin, main_admin_only=True)
text_router.route(REMOVE_SUPER_ADMIN_REGEX, remove_super_admin, main_admin_only=True)
text_router.route(LIST_SUPER_ADMINS_REGEX, list_super_admins)
text_router.route(BROADCAST_ALL_REGEX, broadcast_all, main_admin_only=True)
text_router.route(AUTO_STATS_SET_REGEX, set_auto_stats, admin_only=True)
text_router.route(AUTO_STATS_DISABLE_REGEX, disable_auto_stats, admin_only=True)
text_router.route(SET_AUTO_DELETE_REGEX, set_auto_delete, admin_only=True)
text_router.route(DISABLE_AUTO_DELETE_REGEX, disable_auto_delete, admin_only=True)
text_router.route(CLOSE_GROUP_REGEX, close_group, admin_only=True)
text_router.route(OPEN_GROUP_REGEX, open_group, admin_only=True)
text_router.route(DELETE_MESSAGES_REGEX, delete_messages_command, admin_only=True)
text_router.route(BLOCK_REGEX, block_user, admin_only=True)
text_router.route(UNBLOCK_REGEX, unblock_user, admin_only=True)
text_router.route(SPECIAL_REGEX, special_user, admin_only=True)
text_router.route(BAN_REGEX, ban_user, admin_only=True)
text_router.route(UNBAN_REGEX, unban_user, admin_only=True)
text_router.route(ADD_BUILDER_REGEX, add_builder, admin_only=True)
text_router.route(REMOVE_BUILDER_REGEX, remove_builder, admin_only=True)
text_router.route(LIST_BUILDERS_REGEX, list_builders)
text_router.route(DELETE_BUILDER_STATS_REGEX, delete_builder_stats, admin_only=True)
text_router.route(MERGE_BUILDER_REGEX, merge_builder, admin_only=True)
text_router.route(DELETE_SCENARIO_STATS_REGEX, delete_scenario_stats, admin_only=True)
text_router.route(MERGE_SCENARIO_REGEX, merge_scenario, admin_only=True)
text_router.route(LIST_GAMES_REGEX, list_games)
text_router.route(DELETE_ALL_REGEX, delete_all_games)
text_router.route(DELETE_GAME_REGEX, delete_specific_game)
text_router.route(UNPIN_REGEX, unpin_by_reply, admin_only=True)
text_router.route(PIN_REGEX, pin_by_reply, admin_only=True)
text_router.route(TAG_ALL_REGEX, tag_all, admin_only=True)
text_router.route(STATS_TOTAL_REGEX, show_total_stats)
text_router.route(STATS_BASIC_REGEX, handle_stats_command)
text_router.route(HELP_REGEX, help_handler)
text_router.route(SET_BACKUP_TIME_REGEX, set_backup_time, admin_only=True)

photo_router.route(END_REGEX, process_end)
photo_router.route(START_REGEX, process_start)

async def _handle_group_text(update):
    chat_guid = update.object_guid
    author = update.author_guid or ""
    text = get_update_text(update)
    normalized = normalize_text(text)
    if not normalized:
        return
    _register_group(chat_guid)
    if chat_guid == BROADCAST_GROUP_GUID:
        if author != MAIN_ADMIN_GUID and author not in SUPER_ADMIN_GUIDS:
            return
        if CANCEL_BROADCAST_REGEX.match(normalized):
            await cancel_broadcast(update, None)
            return
        if TAG_ALL_REGEX.match(normalized):
            await tag_all(update, None)
            return
        match = BROADCAST_ALL_REGEX.match(normalized)
        if match:
            await broadcast_all(update, match)
            return
        return
    if author != MAIN_ADMIN_GUID and not is_group_subscribed(chat_guid):
        return
    if author != MAIN_ADMIN_GUID and not is_user_allowed(update):
        return
    first = first_word(normalized)
    message = getattr(update, "message", None)
    reply_id = getattr(message, "reply_to_message_id", None) if message is not None else None
    if author == MAIN_ADMIN_GUID or author in SUPER_ADMIN_GUIDS:
        if CANCEL_BROADCAST_REGEX.match(normalized):
            await cancel_broadcast(update, None)
            return
    if reply_id and normalized in REPLY_DELETE_WORDS:
        if author == MAIN_ADMIN_GUID or author in SUPER_ADMIN_GUIDS or author in ADMIN_GUIDS:
            await delete_by_reply(update, None)
            return
    if reply_id and first in CONFIRM_OR_REJECT_WORDS:
        await process_confirmation(update, reply_id, first)
        return
    is_main_admin = author == MAIN_ADMIN_GUID or author in SUPER_ADMIN_GUIDS
    is_admin = author in ADMIN_GUIDS or author in SUPER_ADMIN_GUIDS
    if reply_id and (is_admin or author in SPECIAL_USERS):
        if START_REGEX.match(normalized) or END_REGEX.match(normalized):
            handled = await _try_reply_photo_command(update, normalized)
            if handled:
                return
    await text_router.dispatch(update, normalized, is_admin, is_main_admin)

async def _handle_group_photo(update):
    chat_guid = update.object_guid
    if chat_guid == BROADCAST_GROUP_GUID:
        return
    author = update.author_guid or ""
    text = get_update_text(update)
    normalized = normalize_text(text)
    if not normalized:
        return
    _register_group(chat_guid)
    if author != MAIN_ADMIN_GUID and not is_group_subscribed(chat_guid):
        return
    if not is_user_allowed(update):
        return
    await photo_router.dispatch(update, normalized)

async def _handle_pv_text(update):
    author = update.author_guid or ""
    if author != MAIN_ADMIN_GUID:
        return
    text = get_update_text(update)
    if not text:
        return
    normalized = normalize_text(text)
    if PV_LIST_GROUPS_REGEX.match(normalized):
        await pv_list_groups(update, None)
        return
    m = PV_ADD_GROUP_REGEX.match(text)
    if m:
        link = m.group(1).strip()
        if link:
            await pv_add_group(update, link)
            return
    m = PV_LEAVE_GROUP_REGEX.match(normalized)
    if m:
        await pv_leave_group(update, m)
        return
    if HELP_REGEX.match(normalized):
        await pv_help_handler(update, None)
        return

@bot.on_message_updates(filters.photo)
async def handle_photo(update):
    chat_guid = update.object_guid
    if not chat_guid.startswith("g"):
        return
    if not processed_message_ids.consume((chat_guid, update.message_id)):
        return
    await _handle_group_photo(update)

@bot.on_message_updates(filters.text)
async def handle_text(update):
    chat_guid = update.object_guid
    if not chat_guid:
        return
    if chat_guid.startswith("c"):
        return
    if not processed_message_ids.consume((chat_guid, update.message_id)):
        return
    if chat_guid.startswith("g"):
        await _handle_group_text(update)
        return
    if chat_guid.startswith("u"):
        await _handle_pv_text(update)
        return

async def run_bot():
    update_task = None
    try:
        await bot.start()
        logger.info("ربات رول بوک راه‌اندازی شد")
        logger.info("وضعیت اولیه: %s", "فعال" if IS_BOT_ACTIVE else "متوقف")
        logger.info("شناسه ادمین اصلی: %s", MAIN_ADMIN_GUID)
        logger.info("تعداد جانشین‌ها: %d", len(SUPER_ADMIN_GUIDS))
        logger.info("حالت ذخیره‌سازی: %s", "database" if USE_DATABASE else "memory")
        logger.info("تعداد گروه‌های ثبت‌شده: %d", len(bot_groups))
        logger.info("گروه پخش: %s", BROADCAST_GROUP_GUID)
        logger.info("تعداد بازی‌های فعال لود‌شده: %d", sum(len(g) for g in active_games.values()))
        logger.info("تعداد pending_starts لود‌شده: %d", len(pending_banners))
        logger.info("تعداد pending_ends لود‌شده: %d", len(pending_ends))
        logger.info("آمار روزانه لود‌شده: %d بازی", game_stats.get("daily_games", 0))
        logger.info("تاریخ آخرین ریست آمار: %s", game_stats.get("last_reset", ""))
        logger.info("تنظیمات لود‌شده: AUTO_DELETE=%s, AUTO_STATS=%s@%s, BACKUP=%s, IS_ACTIVE=%s",
                    AUTO_DELETE_SECONDS, AUTO_STATS_ENABLED, AUTO_STATS_TIME, BACKUP_TIME, IS_BOT_ACTIVE)
        logger.info("مدت اعتبار پیش‌نمایش: %d ثانیه (از حذف خودکار پیروی می‌کند)", get_pending_expire_seconds())
        _reschedule_game_timers()
        _reschedule_pending_expiry()
        schedule_shutdown()
        loop = asyncio.get_running_loop()
        if AUTO_STATS_ENABLED and AUTO_STATS_TIME:
            schedule_auto_stats()
            logger.info("⏰ آمار خودکار از DB بازیابی شد: %s", AUTO_STATS_TIME)
        if USE_DATABASE:
            loop.call_later(1, start_backup_task)
            logger.info("⏰ بکاپ زمان‌بندی شد (ساعت %s)", BACKUP_TIME)
        loop.call_later(2, start_github_sync_task)
        logger.info("⏰ GitHub guid sync زمان‌بندی شد")
        update_task = asyncio.create_task(bot.connection.get_updates())
        await update_task
    except asyncio.CancelledError:
        logger.info("درخواست توقف دریافت شد.")
    except Exception:
        logger.exception("خطای مرگبار در اجرای ربات")
        raise
    finally:
        logger.info("در حال خاموش‌سازی ربات...")
        shutdown_failed = False
        if update_task is not None and not update_task.done():
            update_task.cancel()
            await asyncio.gather(update_task, return_exceptions=True)
        try:
            if hasattr(bot, "connection"):
                await bot.stop()
            logger.info("اتصال ربات بسته شد.")
        except Exception:
            shutdown_failed = True
            logger.exception("خطا هنگام بستن اتصال ربات")
        current_task = asyncio.current_task()
        tasks = {task for task in asyncio.all_tasks() if task is not current_task and not task.done()}
        for task in tasks:
            task.cancel()
        if tasks:
            await asyncio.gather(*tasks, return_exceptions=True)
        if _DB_QUEUE is not None:
            _DB_QUEUE.put(None)
        if _DB_THREAD is not None:
            await asyncio.to_thread(_DB_THREAD.join)
            logger.info("پردازشگر دیتابیس متوقف شد.")
        if DB_CONNECTION is not None:
            try:
                DB_CONNECTION.execute("PRAGMA wal_checkpoint(TRUNCATE)")
                DB_CONNECTION.commit()
                DB_CONNECTION.close()
                logger.info("اتصال دیتابیس بسته شد.")
            except Exception:
                shutdown_failed = True
                logger.exception("خطا هنگام بستن دیتابیس")
        logger.info("خاموش‌سازی ربات کامل شد.")
        if shutdown_failed:
            raise RuntimeError("خاموش‌سازی ربات با خطا مواجه شد.")

def main():
    uvloop.install()
    signal.signal(signal.SIGTERM, _handle_sigterm)
    try:
        _init_storage()
        asyncio.run(run_bot())
    except KeyboardInterrupt:
        logger.info("ربات با درخواست توقف خاموش شد.")
    except SystemExit:
        logger.info("ربات با SIGTERM خاموش شد.")
    except Exception:
        logger.exception("خطای مرگبار")
        raise

if __name__ == "__main__":
    main()
