#!/bin/bash
# Run every folder listed in BATCHDIR/INDEX.tsv through neon_review.sh, 4 at a time
# (NEON_PAR to change), skipping folders that already have response.md; appends ledger rows.
# Usage: neon_batch.sh BATCHDIR   (account choice via NEON_ACCOUNT, default auto)
# It runs a frozen copy of the scripts: bash reads a script while running it, so editing
# neon_review.sh during a batch once truncated four finished responses (2026-12-04).
B=$1; T=$(mktemp -d); cp "$(cd "$(dirname "$0")" && pwd)"/*.sh $T/   # frozen copy: editing a running bash script breaks it
 L=/mnt/project-files/neon_reviews/ledger.tsv
one() {
  f=$1; d=$B/$f
  [ -s "$d/response.md" ] && { echo "$f SKIP(done)"; return; }
  bash $T/neon_review.sh "$d" > "$d/run.log" 2>&1; rc=$?
  echo "$f rc=$rc"
  [ $rc -eq 0 ] && flock /tmp/neon_ledger.lock python3 - "$d" "$(realpath --relative-to=/mnt/project-files/neon_reviews $B)/$f" "$L" <<'PY'
import json,sys
m=json.load(open(sys.argv[1]+'/response.json')); u=m.get('usage') or {}
row=[m['finished_utc'],sys.argv[2],m['model_requested'],m.get('conversation_id') or '',u.get('input_tokens',''),u.get('output_tokens',''),u.get('thinking_tokens',''),u.get('cache_read_tokens',''),m.get('duration_seconds',''),m.get('status','')]
open(sys.argv[3],'a').write('\t'.join(map(str,row))+'\n')
PY
}
export -f one; export B T L
tail -n +2 $B/INDEX.tsv | xargs -P ${NEON_PAR:-4} -I{} bash -c 'one {}'
echo ALLDONE
