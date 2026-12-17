#!/usr/bin/env python3
"""Read-only quota pace report from the local T3 provider caches.

    python3 scripts/pace.py                 # reads ~/.t3/caches
    python3 scripts/pace.py --dir DIR       # reads DIR/{codex,claudeAgent,antigravity,muse}.json
    python3 scripts/pace.py --now ISO       # fixes the clock, for tests
    python3 scripts/pace.py --codex-start ISO PERCENT  # compare two weekly readings

Only usageLimits.windows is used. Nothing is fetched and no account details
are printed. For antigravity only windows whose label mentions Gemini count.
Fields that are missing are reported as unavailable, never guessed.

Weekly windows get a pace gap, the used share minus the elapsed share, with
elapsed measured at the snapshot time so both figures describe the same
moment. Short windows (sessions, under a day) are caps and get headroom only.
An optional starting reading gives the observed change only within the
same weekly window. This does not estimate an unobserved rolling daily burn.
"""
import argparse
import json
import math
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

PROVIDERS = ("claudeAgent", "codex", "antigravity", "muse")
DEFAULT_DIR = Path.home() / ".t3" / "caches"
STALE_MINS = 90  # display flag only, nothing is decided from it
SHORT_MINS = 1440
WEEK_DAYS = 7
TARGETS = {
    "claudeAgent": "target is to pace, used share not above elapsed share",
    "codex": "target is at most 105% of a daily allotment",
    "antigravity": "Gemini windows only, no target set",
    "muse": "Muse provider allowance across models",
}


def number(x):
    return x if type(x) in (float, int) and math.isfinite(x) else None


def parse_time(s):
    if not isinstance(s, str):
        return None
    try:
        t = datetime.fromisoformat(s.replace("Z", "+00:00"))
    except ValueError:
        return None
    return t if t.tzinfo else t.replace(tzinfo=timezone.utc)


def load_snapshot(directory, provider):
    """Return (checked_at, windows) with None and [] for whatever is absent."""
    try:
        data = json.loads((Path(directory) / f"{provider}.json").read_text())
        limits = data.get("usageLimits") or {}
        windows = limits.get("windows")
        checked = parse_time(limits.get("checkedAt")) or parse_time(data.get("checkedAt"))
    except (OSError, ValueError, AttributeError):
        return None, []
    return checked, [w for w in windows if isinstance(w, dict)] if isinstance(windows, list) else []


def select_windows(provider, windows):
    if provider == "antigravity":
        return [w for w in windows if "gemini" in str(w.get("label", "")).lower()]
    return windows


def assess(window, now, checked=None):
    """Numbers for one window. Keys are None when they cannot be known."""
    used = number(window.get("usedPercent"))
    dur = number(window.get("windowDurationMins"))
    dur = dur if dur and dur > 0 else None
    reset = parse_time(window.get("resetsAt"))
    ref = checked or now
    kind = window.get("kind")
    short = kind == "session" or (dur is not None and dur < SHORT_MINS)
    out = {"label": str(window.get("label") or window.get("id") or "window"),
           "short": short, "used": used, "elapsed": None, "gap": None,
           "to_reset": None, "reset_passed": False, "tol": None}
    if reset is not None:
        out["to_reset"] = reset - now
        out["reset_passed"] = reset <= now
    if reset is not None and dur is not None:
        out["elapsed"] = min(100.0, max(0.0, 100.0 * (1 - (reset - ref).total_seconds() / 60 / dur)))
    if used is not None:
        out["tol"] = 0.5 if used == int(used) else 0.0  # integer percentages are rounded
        if out["elapsed"] is not None and not out["reset_passed"]:
            out["gap"] = used - out["elapsed"]
    return out


def pct(x):
    return "unavailable" if x is None else (f"{x:.0f}%" if x == int(x) else f"{x:.1f}%")


def span(td):
    if td is None:
        return "unavailable"
    mins = int(td.total_seconds() // 60)
    d, rem = divmod(abs(mins), 1440)
    h, m = divmod(rem, 60)
    text = f"{d}d {h}h" if d else (f"{h}h {m:02d}m" if h else f"{m}m")
    return text if mins >= 0 else text + " ago"


def window_lines(a):
    if a["reset_passed"]:
        return [f"  {a['label']}  reset time has passed, the snapshot figures no longer apply"]
    head = f"  {a['label']}  used {pct(a['used'])}  elapsed {pct(a['elapsed'])}  resets in {span(a['to_reset'])}"
    if a["used"] is None:
        return [head]
    if a["short"]:
        return [head + f"  cap headroom about {100 - a['used']:.0f} points"]
    if a["gap"] is None:
        return [head + "  pace unavailable"]
    g, tol = a["gap"], a["tol"]
    word = "on pace within rounding" if abs(g) <= tol else ("over pace" if g > 0 else "under pace")
    return [head + f"  gap {g:+.1f} points, {word}"]


def codex_change(start, checked, now, windows):
    """Compare like weekly readings only. Never extrapolate a daily rate."""
    at, before = start
    if checked and at < checked <= now:
        for w in windows:
            if w.get("windowDurationMins") != WEEK_DAYS * SHORT_MINS:
                continue
            reset = parse_time(w.get("resetsAt"))
            after = number(w.get("usedPercent"))
            if (reset and reset - timedelta(days=WEEK_DAYS) <= at < checked < reset
                    and now < reset and after is not None and before <= after <= 100):
                return (f"  change since {at.isoformat()} through the snapshot "
                        f"({span(checked-at)}) about {after-before:.1f} weekly points")
    return "  change unavailable, require two ordered readings in the active weekly window"


def report(provider, directory, now, codex_start=None):
    checked, windows = load_snapshot(directory, provider)
    windows = select_windows(provider, windows)
    if checked is None:
        age = "checkedAt unavailable, staleness unknown"
    else:
        mins = int((now - checked).total_seconds() // 60)
        age = f"checked {span(now - checked)} ago"
        if mins < 0:
            age = "checkedAt is ahead of the clock"
        elif mins > STALE_MINS:
            age += f", older than {STALE_MINS} minutes, treat as stale"
    lines = [f"{provider}  {age}", f"  {TARGETS[provider]}"]
    if not windows:
        return lines + ["  no usage windows available"]
    assessed = [assess(w, now, checked) for w in windows]
    for a in assessed:
        lines += window_lines(a)
    if not any(a["short"] for a in assessed):
        lines.append("  short window cap unavailable, none reported")
    if provider == "codex":
        if codex_start is not None:
            lines.append(codex_change(codex_start, checked, now, windows))
        day = 100.0 / WEEK_DAYS
        lines.append(f"  daily allotment is one seventh of the weekly budget, about {day:.1f} points, "
                     f"and 105% of that is about {1.05 * day:.1f} points")
        for w, a in zip(windows, assessed):
            reset = parse_time(w.get("resetsAt"))
            if (not checked or checked > now or not reset or a["used"] is None
                    or w.get("windowDurationMins") != WEEK_DAYS * SHORT_MINS):
                continue
            start = reset - timedelta(days=WEEK_DAYS)
            if start <= checked <= now < start + timedelta(days=1):
                lines.append(f"  first 24 hours of this window, {pct(a['used'])} of weekly quota "
                             f"used since reset as of the snapshot")
                break
        else:
            if codex_start is None:
                lines.append("  today's burn unavailable from one snapshot, record a starting value to compare")
    return lines


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--dir", default=str(DEFAULT_DIR), help="cache directory")
    p.add_argument("--now", help="ISO time to use instead of the clock")
    p.add_argument("--codex-start", nargs=2, metavar=("ISO", "PERCENT"),
                   help="time and used weekly percentage of an earlier Codex snapshot")
    args = p.parse_args(argv)
    now = parse_time(args.now) if args.now else datetime.now(timezone.utc)
    if now is None:
        p.error("--now must be an ISO time")
    start = None
    if args.codex_start:
        at = parse_time(args.codex_start[0])
        try:
            before = float(args.codex_start[1])
        except ValueError:
            before = None
        if at is None or before is None or not 0 <= before <= 100:
            p.error("--codex-start requires an ISO time and a percentage from 0 to 100")
        start = at, before
    print("\n\n".join("\n".join(report(prov, args.dir, now, start)) for prov in PROVIDERS))
    print("\nSome cached percentages are rounded to whole numbers, so small gaps carry no information.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
