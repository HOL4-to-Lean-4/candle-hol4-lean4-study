#!/usr/bin/env python3
"""API-reported token usage of one codex_astra.sh run, read from Codex's per-call session record.

  codex_usage.py OUTPREFIX [OUTPREFIX ...]      prints one JSON line per run

The thread id is the first event of OUTPREFIX.raw (written as soon as the run starts). Codex appends a token_count event to
OUTPREFIX.codex/sessions/YYYY/MM/DD/rollout-*-THREAD.jsonl after every model call; its total_token_usage is cumulative, so the
last one is the run's usage up to its last completed call, also when the run was killed. Runs made with --ephemeral
(before 9 Dec 2026) have no session file: usage None.

compactions: one entry each time Codex replaced the history by a summary (its call is part of `usage`): time, tokens in context
before (last request plus its answer) and after (input of the next request; None if the run ended there), and the usage of the
compaction call itself. calls_above_272k: requests at OpenAI's long-context price."""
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


KEYS = ("input_tokens", "cached_input_tokens", "output_tokens")


def events(path):
    """The model calls and compactions of one session file, in order: {"kind": "call"|"compaction", "utc", input, cached, output}.
    Codex repeats a token_count event without a new call; only a changed cumulative total counts as a call."""
    ev, prev = [], (0, 0, 0)
    with open(path, encoding="utf-8", errors="replace") as f:
        for l in f:
            if '"token_count"' not in l and '"compacted"' not in l:
                continue
            try:
                o = json.loads(l)
            except Exception:
                continue
            p = o.get("payload") or {}
            if o.get("type") == "compacted":
                if ev and ev[-1]["kind"] == "call":  # the call just before the record wrote the summary
                    ev[-1]["kind"] = "compaction"; ev[-1]["utc"] = o.get("timestamp")
            elif p.get("type") == "token_count" and p.get("info"):
                t = p["info"].get("total_token_usage") or {}
                now = tuple(t.get(k) or 0 for k in KEYS)
                if now != prev:
                    ev.append({"kind": "call", "utc": o.get("timestamp"), **{k: a - b for k, a, b in zip(KEYS, now, prev)}})
                    prev = now
    return ev


def compactions(ev):
    out = []
    for i, e in enumerate(ev):
        if e["kind"] == "compaction":
            b = next((x for x in reversed(ev[:i]) if x["kind"] == "call"), None)
            a = next((x for x in ev[i + 1:] if x["kind"] == "call"), None)
            out.append({"utc": e["utc"], "before": b and b["input_tokens"] + b["output_tokens"], "after": a and a["input_tokens"],
                        "call_usage": {k: e[k] for k in KEYS}})
    return out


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
    ev = events(files[0])
    return {"thread_id": tid, "path": files[0], "usage": usage, "calls": calls, "last_call_utc": last_ts, "open_call": open_call,
            "compactions": compactions(ev), "max_request_input": max((e["input_tokens"] for e in ev), default=0),
            "calls_above_272k": sum(e["input_tokens"] > 272000 for e in ev)}


if __name__ == "__main__":
    for a in sys.argv[1:]:
        a = a[:-4] if a.endswith(".raw") else a
        print(json.dumps({"run": a, **(rollout_usage(a) or {"usage": None})}))
