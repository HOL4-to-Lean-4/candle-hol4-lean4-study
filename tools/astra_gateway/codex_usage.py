#!/usr/bin/env python3
"""API-reported token usage of one codex_astra.sh run, read from Codex's per-call session record.

  codex_usage.py OUTPREFIX [OUTPREFIX ...]      prints one JSON line per run

The thread id is the first event of OUTPREFIX.raw (written as soon as the run starts). Codex appends a token_count event to
OUTPREFIX.codex/sessions/YYYY/MM/DD/rollout-*-THREAD.jsonl after every model call; its total_token_usage is cumulative, so the
last one is the run's usage up to its last completed call, also when the run was killed. Runs made with --ephemeral
(before 9 Dec 2026) have no session file: usage None."""
import glob, json, os, sys


def thread_id(out):
    try:
        with open(out + ".raw", encoding="utf-8", errors="replace") as f:
            for l in f:
                try:
                    o = json.loads(l)
                except Exception:
                    continue
                if o.get("type") == "thread.started":
                    return o.get("thread_id")
    except FileNotFoundError:
        pass
    return None


def rollout_usage(out, codex_home=None):
    tid = thread_id(out)
    if not tid:
        return None
    home = codex_home or out + ".codex"  # codex_astra.sh's per-run Codex home
    files = glob.glob(os.path.join(home, "sessions", "*", "*", "*", f"rollout-*{tid}.jsonl"))
    if not files:
        return {"thread_id": tid, "path": None, "usage": None, "calls": 0}
    usage, calls, last_ts, open_call = None, 0, None, False
    with open(files[0], encoding="utf-8", errors="replace") as f:
        for l in f:
            try:
                o = json.loads(l)
            except Exception:
                continue  # a line cut by a kill
            p = o.get("payload")
            if isinstance(p, dict) and p.get("type") == "token_count" and p.get("info"):
                usage = p["info"].get("total_token_usage"); calls += 1; last_ts = o.get("timestamp"); open_call = False
            elif o.get("type") == "response_item" and isinstance(p, dict) and (p.get("type") in ("custom_tool_call", "function_call", "reasoning")
                                                                             or (p.get("type") == "message" and p.get("role") == "assistant")):
                open_call = True
    # open_call: the model answered (an item exists) after the last token_count, but Codex writes a response's token_count only
    # once its tool calls have run, so a kill at that point loses that one response's usage (it is not in `usage`).
    return {"thread_id": tid, "path": files[0], "usage": usage, "calls": calls, "last_call_utc": last_ts, "open_call": open_call}


if __name__ == "__main__":
    for a in sys.argv[1:]:
        a = a[:-4] if a.endswith(".raw") else a
        print(json.dumps({"run": a, **(rollout_usage(a) or {"usage": None})}))
