#!/usr/bin/env bash
# Run `codex exec` with Astra through the SSS gateway, with the same flags as audit/real/run.py step S1.
#
#   tools/astra_gateway/codex_astra.sh WORKDIR OUTPREFIX [MODEL] < prompt.md
#
# Writes OUTPREFIX.raw (Codex JSON events), .last (final answer), .err, and .meta.json with:
#   requested model, the model the gateway reports (one tiny probe call just before the run,
#   because Codex events do not carry the model name), Codex token usage, seconds, exit code.
# Gateway: GPT_HH_BASE_URL/GPT_HH_KEY first; if they are unset or the probe fails, SSS_BASE_URL/SSS_GPT_KEY
# (cloud environment "Default"). ASTRA_GATEWAY=GPT_HH|SSS forces one. Needs codex (npm install -g @openai/codex).
# SANDBOX (default read-only) may be set to workspace-write for runs that edit WORKDIR.
# The key stays in the environment; Codex reads it through env_key.
set -euo pipefail
W=$1; OUT=$2; MODEL=${3:-gpt-6.2-astra}
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "$OUT"); mkdir -p "$(dirname "$OUT")"
export CODEX_HOME=${CODEX_HOME:-$HOME/.codex-sss}; mkdir -p "$CODEX_HOME"

PROBE=""; GW=""
for g in ${ASTRA_GATEWAY:-GPT_HH SSS}; do
  case $g in GPT_HH) BV=GPT_HH_BASE_URL; KV=GPT_HH_KEY;; SSS) BV=SSS_BASE_URL; KV=SSS_GPT_KEY;; *) continue;; esac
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
      case $g in GPT_HH) BV=GPT_HH_BASE_URL; KV=GPT_HH_KEY;; SSS) BV=SSS_BASE_URL; KV=SSS_GPT_KEY;; *) continue;; esac
      [[ -n "${!BV:-}" && -n "${!KV:-}" ]] || continue
      if PROBE=$(ASTRA_GATEWAY=$g python3 "$HERE/astra.py" probe -m "$MODEL" 2>>"$OUT.gw.err"); then GW=$g; break; fi
    done
  done
  echo "$(date -u +%FT%TZ) gateway wait ended: ${GW:-none} after $(( $(date +%s) - t0 )) s" >> "$OUT.gw.err"
fi
[[ -n $GW ]] || { echo "no Astra gateway answered (see $OUT.gw.err)" >&2; exit 3; }
B=${!BV%/}; [[ $B == */v1 ]] || B=$B/v1
SANDBOX=${SANDBOX:-read-only}

FEATS="memories plugins apps browser_use computer_use multi_agent image_generation skill_search goals in_app_browser tool_suggest"
DIS=(); for f in $FEATS; do DIS+=(--disable "$f"); done

t0=$(date +%s); rc=0
(cd "$W" && codex exec -m "$MODEL" -s "$SANDBOX" --skip-git-repo-check --ephemeral \
  -c model_provider=sss -c model_providers.sss.name=SSS -c "model_providers.sss.base_url=\"$B\"" \
  -c "model_providers.sss.env_key=\"$KV\"" -c 'model_providers.sss.wire_api="responses"' \
  -c project_doc_max_bytes=0 -c web_search=disabled -c model_reasoning_effort=high \
  --json -o "$OUT.last" "${DIS[@]}" -) > "$OUT.raw" 2> "$OUT.err" || rc=$?
dt=$(( $(date +%s) - t0 ))

GW=$GW python3 - "$OUT" "$MODEL" "$dt" "$rc" "$PROBE" <<'EOF'
import json, os, sys
out, model, dt, rc, probe = sys.argv[1:6]
usage = None
for l in open(out + ".raw", encoding="utf-8", errors="replace"):
    try:
        o = json.loads(l)
    except Exception:
        continue
    if o.get("type") == "turn.completed":
        usage = o.get("usage")
p = json.loads(probe)
meta = {"requested_model": model, "reported_model": p.get("reported_model"), "probe": p, "via": "codex exec + " + os.environ.get("GW", "?") + " gateway", "gateway": os.environ.get("GW"),
        "usage": usage, "seconds": int(dt), "rc": int(rc)}
json.dump(meta, open(out + ".meta.json", "w"), indent=1)
print(json.dumps({k: meta[k] for k in ("requested_model", "reported_model", "usage", "seconds", "rc")}))
EOF
exit $rc
