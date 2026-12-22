#!/bin/bash
# Pack the raw transcripts and work files that stay out of the public repository and commit them to the PRIVATE
# repository HOL4-to-Lean-4/cakeml-lean4-raw, as plain files under raw-<date>/.   bash scripts/backup_raw.sh
#   WORK_ROOT  folder that holds ts_ws/, prove2/ and NUS/ (default ~/work on Linux, /e on the PC's Git Bash)
#   RAW_REPO   an existing clone of the private repository to use instead of a fresh one
#   DRY=1      do everything except the push
# Needs git push access and ripgrep. Archives are dated and complete; to restore, only the newest one is needed (CONTINUE.md).
# Why no release any more: cloud sessions may not create releases, and the release held the same files.
set -e -o pipefail
if [ -z "$WORK_ROOT" ]; then [ -d /e/ts_ws ] && WORK_ROOT=/e || WORK_ROOT=$HOME/work; fi
R=HOL4-to-Lean-4/cakeml-lean4-raw; T=raw-$(date +%F); N=candle_raw_$(date +%F)
[ "$(gh api repos/$R --jq .private)" = true ] || { echo "$R is not private (or not reachable); nothing uploaded"; exit 1; }
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
if [ -n "$RAW_REPO" ]; then C=$RAW_REPO; else C=$W/raw   # only tools/ and the new folder are checked out: all of main is 7 GB
  git clone -q --depth 1 --filter=blob:none --sparse https://github.com/$R.git "$C"; git -C "$C" sparse-checkout set tools "$T"; fi
cd "$WORK_ROOT"
{
  for d in ts_ws/runs ts_ws/runs_run0_incomplete_src ts_ws/prove ts_ws/prove_ts ts_ws/prove2_ctl ts_ws/probe ts_ws/ground prove2; do
    if [ -d "$d" ]; then find "$d" -type f -not -path "*/.lake/*" -not -path "*/HOL4-src/*" -not -path "*/hol4/*" -not -path "*/__pycache__/*" -not -path "*/shell_snapshots/*"; fi
  done
  if [ -d ts_ws/mut_work ]; then find ts_ws/mut_work -maxdepth 1 -type f; fi
  if [ -d NUS/mcomp/Dissertation/candle_study/audit ]; then find NUS/mcomp/Dissertation/candle_study/audit -path "*runs*" \( -name "*.raw" -o -name "*.err" -o -name "*.last" \); fi
  # the withheld scoring keys, so that cloud sessions can run analyse.py and make_csv.py
  for f in NUS/mcomp/Dissertation/candle_study/baselines/ts_runs_v2/scoring/key.csv NUS/mcomp/Dissertation/candle_study/audit/real/check/check_key.csv; do
    if [ -f "$f" ]; then echo "$f"; fi
  done
} | sort -u > "$W/$N.files.txt"
[ -s "$W/$N.files.txt" ] || { echo "no raw files under $WORK_ROOT; nothing uploaded"; exit 1; }
# the scanner prints file names only; it also stops the backup when the scan itself fails
tr '\n' '\0' < "$W/$N.files.txt" | xargs -0 bash "$C/tools/scan_keys.sh" || { echo "nothing uploaded"; exit 1; }
mkdir -p "$C/$T"; rm -f "$C/$T/$N".*
tar -czf "$W/$N.tar.gz" -T "$W/$N.files.txt"
cp "$W/$N.files.txt" "$C/$T/"
if [ "$(stat -c %s "$W/$N.tar.gz")" -lt 95000000 ]; then cp "$W/$N.tar.gz" "$C/$T/"
else split -b 90M -d -a 2 "$W/$N.tar.gz" "$C/$T/$N.tar.gz.part"; fi   # to restore: cat *.part* | tar -xzf -
(cd "$C/$T" && sha256sum $N.tar.gz* > $N.sha256)
git -C "$C" add "$T"
git -C "$C" diff --cached --quiet || git -C "$C" commit -q -m "Raw files, ${T#raw-}"
if [ "$DRY" = 1 ]; then git -C "$C" push --dry-run origin HEAD:main; echo "dry run: not pushed"; exit 0; fi
git -C "$C" pull -q --rebase origin main && git -C "$C" push -q origin HEAD:main
echo "pushed $T ($(wc -l < "$W/$N.files.txt") files)"
