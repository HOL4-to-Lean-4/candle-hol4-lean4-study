#!/usr/bin/env bash
# Run `codex exec` with Astra through the SSS gateway, with the same flags as audit/real/run.py step S1.
#
#   tools/astra_gateway/codex_astra.sh WORKDIR OUTPREFIX [MODEL] < prompt.md
#
# Writes OUTPREFIX.raw (Codex JSON events), .last (final answer), .err, and .meta.json with:
#   requested model, the model the gateway reports (one tiny probe call just before the run,
#   because Codex events do not carry the model name), Codex token usage, seconds, exit code.
# Gateway: GPT_HH_BASE_URL/GPT_HH_KEY first; if they are unset or the probe fails, SSS_BASE_URL/SSS_GPT_KEY
# (cloud environment "Default"). ASTRA_GATEWAY=GPT_HH|SSS|SSS_BACK|SSS_BACK2 (list, in order) forces one; SSS_BACK/SSS_BACK2 =
# SSS with the keys SSS_GPT_KEY_BACK/SSS_GPT_KEY_BACK2 (author, 10 Dec 2026, M4 GPT arms). Needs codex (npm install -g @openai/codex).
# CODEX_CONTEXT_WINDOW=N sets Codex model_context_window. Default 272000 (author, 22 Dec 2026; the CakeML M4-M7 runs used 500000): OpenAI charges a request
# above 272,000 input tokens at the long-context price. CODEX_COMPACT_LIMIT=N sets model_auto_compact_token_limit, default 90% of the window (Codex 0.179.0
# never lets it be higher). Above it, Codex replaces the history by a summary, also in the middle of a turn, and the run goes on. Each compaction is listed in
# .meta.json ("compactions": time, context before and after, usage of the compaction call), as is the number of calls above 272,000.
# SANDBOX (default read-only) may be set to workspace-write for runs that edit WORKDIR.
# The key stays in the environment; Codex reads it through env_key.
# Per-call usage (9 Dec 2026, cakeml-lean4 DECISIONS 49): the run is NOT --ephemeral, so Codex appends a token_count event with the
# API-reported usage to its session file (OUTPREFIX.codex/sessions/.../rollout-*-THREAD.jsonl) after every model call. A run killed
# before turn.completed (container restart) keeps its usage up to the last call: tools/astra_gateway/codex_usage.py OUTPREFIX reads it.
# Memories and the other cross-run features stay disabled (FEATS), so a session file is never read by a later run.
set -euo pipefail
W=$1; OUT=$2; MODEL=${3:-gpt-6.2-astra}
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "$OUT"); mkdir -p "$(dirname "$OUT")"
# Each run gets its own Codex home OUTPREFIX.codex (9 Dec 2026): the session file it now keeps holds the run's whole transcript,
# so a shared home would let a later run (e.g. a prover) read an earlier run's transcript (e.g. a translator that saw HOL4 proofs).
export CODEX_HOME=${CODEX_RUN_HOME:-$OUT.codex}; mkdir -p "$CODEX_HOME"

PROBE=""; GW=""
for g in ${ASTRA_GATEWAY:-GPT_HH SSS}; do
  case $g in GPT_HH) BV=GPT_HH_BASE_URL; KV=GPT_HH_KEY;; SSS) BV=SSS_BASE_URL; KV=SSS_GPT_KEY;; SSS_BACK) BV=SSS_BASE_URL; KV=SSS_GPT_KEY_BACK;; SSS_BACK2) BV=SSS_BASE_URL; KV=SSS_GPT_KEY_BACK2;; *) continue;; esac
  [[ -n "${!BV:-}" && -n "${!KV:-}" ]] || continue
  if PROBE=$(ASTRA_GATEWAY=$g python3 "$HERE/astra.py" probe -m "$MODEL" 2>>"$OUT.gw.err"); then GW=$g; break; fi
done
# GW_WAIT=SECONDS (added 4 Dec 2026): when no gateway answers, retry the probe every 120 s for up to SECONDS before giving up,
# so a job pauses while GPT_HH refuses (502/503/429) and resumes on the same gateway and model (plan v3.5: never switch model).
if [[ -z $GW && ${GW_WAIT:-0} -gt 0 ]]; then
  t0=$(date +%s)
  while [[ -z $GW && $(( $(date +%s) - t0 )) -lt $GW_WAIT ]]; do
    sleep 120
    for g in ${ASTRA_GATEWAY:-GPT_HH SSS}; do
      case $g in GPT_HH) BV=GPT_HH_BASE_URL; KV=GPT_HH_KEY;; SSS) BV=SSS_BASE_URL; KV=SSS_GPT_KEY;; SSS_BACK) BV=SSS_BASE_URL; KV=SSS_GPT_KEY_BACK;; SSS_BACK2) BV=SSS_BASE_URL; KV=SSS_GPT_KEY_BACK2;; *) continue;; esac
      [[ -n "${!BV:-}" && -n "${!KV:-}" ]] || continue
      if PROBE=$(ASTRA_GATEWAY=$g python3 "$HERE/astra.py" probe -m "$MODEL" 2>>"$OUT.gw.err"); then GW=$g; break; fi
    done
  done
  echo "$(date -u +%FT%TZ) gateway wait ended: ${GW:-none} after $(( $(date +%s) - t0 )) s" >> "$OUT.gw.err"
fi
[[ -n $GW ]] || { echo "no Astra gateway answered (see $OUT.gw.err)" >&2; exit 3; }
B=${!BV%/}; [[ $B == */v1 ]] || B=$B/v1
SANDBOX=${SANDBOX:-read-only}
CODEX_CONTEXT_WINDOW=${CODEX_CONTEXT_WINDOW:-272000}; export CODEX_CONTEXT_WINDOW
export CODEX_COMPACT_LIMIT=${CODEX_COMPACT_LIMIT:-$((CODEX_CONTEXT_WINDOW * 9 / 10))}

FEATS="memories plugins apps browser_use computer_use multi_agent image_generation skill_search goals in_app_browser tool_suggest"
DIS=(); for f in $FEATS; do DIS+=(--disable "$f"); done

t0=$(date +%s); rc=0
(cd "$W" && codex exec -m "$MODEL" -s "$SANDBOX" --skip-git-repo-check \
  -c model_provider=sss -c model_providers.sss.name=SSS -c "model_providers.sss.base_url=\"$B\"" \
  -c "model_providers.sss.env_key=\"$KV\"" -c 'model_providers.sss.wire_api="responses"' \
  -c project_doc_max_bytes=0 -c web_search=disabled -c model_reasoning_effort=high -c model_context_window=$CODEX_CONTEXT_WINDOW -c model_auto_compact_token_limit=$CODEX_COMPACT_LIMIT \
  --json -o "$OUT.last" "${DIS[@]}" -) > "$OUT.raw" 2> "$OUT.err" || rc=$?
dt=$(( $(date +%s) - t0 ))

GW=$GW python3 - "$OUT" "$MODEL" "$dt" "$rc" "$PROBE" "$HERE" <<'EOF'
import json, os, sys
out, model, dt, rc, probe, here = sys.argv[1:7]
sys.path.insert(0, here); import codex_usage
usage = None
for l in open(out + ".raw", encoding="utf-8", errors="replace"):
    try:
        o = json.loads(l)
    except Exception:
        continue
    if o.get("type") == "turn.completed":
        usage = o.get("usage")
roll = codex_usage.rollout_usage(out, os.environ.get("CODEX_HOME"))  # per-call record; used when the run ended without turn.completed
src = "turn.completed"
if usage is None and roll and roll.get("usage"):
    usage, src = roll["usage"], "rollout"
p = json.loads(probe)
meta = {"requested_model": model, "reported_model": p.get("reported_model"), "probe": p, "via": "codex exec + " + os.environ.get("GW", "?") + " gateway", "gateway": os.environ.get("GW"),
        "usage": usage, "usage_source": src if usage else None, "rollout": (roll or {}).get("path"), "model_calls": (roll or {}).get("calls"), "open_call": (roll or {}).get("open_call"),
        "seconds": int(dt), "rc": int(rc), "context_window": os.environ.get("CODEX_CONTEXT_WINDOW"), "compact_limit": os.environ.get("CODEX_COMPACT_LIMIT"),
        "compactions": (roll or {}).get("compactions"), "max_request_input": (roll or {}).get("max_request_input"), "calls_above_272k": (roll or {}).get("calls_above_272k")}
json.dump(meta, open(out + ".meta.json", "w"), indent=1)
print(json.dumps({k: meta[k] for k in ("requested_model", "reported_model", "usage", "seconds", "rc")}))
EOF
exit $rc
