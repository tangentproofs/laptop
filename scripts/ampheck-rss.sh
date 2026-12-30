#!/usr/bin/env bash
# Run from the repository root after lake build Ampheck AmpheckReplay AmpheckMain.
# Redirect stdout to a TSV file. Lean diagnostics go to stderr.
set -euo pipefail
export LEAN_NUM_THREADS=1 LC_ALL=C
report=$(mktemp)
trap 'rm -f "$report"' EXIT
printf 'module\tpeak_KiB\n'
git ls-files -- Ampheck.lean AmpheckMain.lean 'Ampheck/*.lean' |
while IFS= read -r file; do
  "${TIME_BIN:-/usr/bin/time}" -v -o "$report" lake env lean "$file" >&2
  awk -v file="$file" '/Maximum resident set size/ {print file "\t" $NF; found=1}
    END {exit !found}' "$report"
done
