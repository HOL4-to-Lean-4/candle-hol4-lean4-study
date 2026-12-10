#!/bin/bash
# Run one Gemini Neon review.  Usage: neon_review.sh REQUEST_DIR
# REQUEST_DIR holds prompt.md plus any files to review. Neon runs with REQUEST_DIR as
# its working directory (it can read the files; print mode denies tools that need
# approval). Writes REQUEST_DIR/response.md and REQUEST_DIR/response.json
# (model, account slot, conversation id, token usage).
#
# Account choice (see README "Account slots"):
#   NEON_ACCOUNT=N     use slot N only.
#   NEON_ACCOUNT=auto  (default) try the slots in NEON_ACCOUNTS (default "1 2 3") in order.
#                      A slot that is not signed in is skipped. A slot that hits its
#                      quota is marked until agy's "Resets in ..." time (or for
#                      NEON_QUOTA_COOLDOWN seconds, default 5 h, if agy gives none), is
#                      tried last until then, and the request moves to the next slot.
# Exit: 0 done, 2 no slot signed in, 4 slot's plan lacks the model, 3 every slot out of quota, 1 other error.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=$(cd "$1" && pwd)
model=${NEON_MODEL:-gemini-4-neon-high}
REAL_HOME=$(getent passwd "$(id -un)" | cut -d: -f6)
MARK=$REAL_HOME/.neon_accounts; mkdir -p "$MARK"
# Quota markers are per slot AND model family: agy counts Gemini and Claude quotas separately
# (2026-12-10: slot 1 out of Gemini quota still served Claude Opus).
case "$model" in claude-*) QF=claude_;; *) QF=;; esac

if [ "${NEON_ACCOUNT:-auto}" = "auto" ]; then
  now=$(date +%s); fresh=(); cooled=()
  for a in ${NEON_ACCOUNTS:-1 2 3}; do
    ready=$(cat "$MARK/quota_hit_$QF$a" 2>/dev/null || echo 0)   # epoch when the slot's quota resets
    if [ "$now" -lt "$ready" ]; then cooled+=("$a"); else fresh+=("$a"); fi
  done
  best=2
  for a in "${fresh[@]}" "${cooled[@]}"; do      # slots still cooling down are a last resort
    NEON_ACCOUNT=$a bash "$0" "$dir"; rc=$?
    case $rc in
      0) exit 0;;
      2) echo "slot $a not signed in, trying next";;
      4) echo "slot $a: plan lacks $model, trying next";;
      3) echo "slot $a out of quota, trying next"; best=3;;
      *) exit $rc;;
    esac
  done
  exit $best
fi

bash "$here/neon_check.sh" >/dev/null; rc=$?; [ $rc -ne 0 ] && { echo "slot $NEON_ACCOUNT: not usable (rc=$rc; 2 = sign-in needed, 4 = plan lacks $model)"; exit $rc; }
eval "$(bash "$here/start_keyring.sh")"
cd "$dir"
agy --model "$model" --output-format json --print-timeout "${NEON_TIMEOUT:-3600s}" \
    -p "$(cat prompt.md)" > response.raw.json 2> response.stderr
if grep -qiE 'exhausted your quota|quota reached|usage limit reached|RESOURCE_EXHAUSTED|rate.?limit|quota exceeded' response.raw.json response.stderr 2>/dev/null \
   && ! python3 -c "import json,sys;sys.exit(0 if json.load(open('response.raw.json')).get('status')=='SUCCESS' else 1)" 2>/dev/null; then
  # agy says e.g. "Resets in 93h9m28s"; mark the slot until then (else NEON_QUOTA_COOLDOWN).
  wait=$(grep -ohE 'Resets in [0-9hms]+' response.raw.json response.stderr 2>/dev/null | head -1 | python3 -c "
import re,sys;t=sys.stdin.read();m=re.findall(r'(\d+)([hms])',t)
print(sum(int(n)*{'h':3600,'m':60,'s':1}[u] for n,u in m) if m else '')")
  echo $(( $(date +%s) + ${wait:-${NEON_QUOTA_COOLDOWN:-18000}} )) > "$MARK/quota_hit_$QF$NEON_ACCOUNT"
  mv response.raw.json "response.quota_slot$NEON_ACCOUNT.json" 2>/dev/null
  echo "slot $NEON_ACCOUNT: quota exhausted"; exit 3
fi
python3 - "$model" <<'PY'
import json,sys,os,datetime
r=json.load(open('response.raw.json'))
open('response.md','w').write(r.get('response',''))
meta={k:r.get(k) for k in ('conversation_id','status','duration_seconds','num_turns','usage')}
meta['model_requested']=sys.argv[1]; meta['neon_account']=os.environ.get('NEON_ACCOUNT','1'); meta['finished_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
json.dump(meta,open('response.json','w'),indent=1); print(meta['status'],meta['usage'])
PY
