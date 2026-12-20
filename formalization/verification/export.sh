#!/usr/bin/env bash
# Additional proof-term roundtrip for the declarations in Check.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p .lake/verification
file=.lake/verification/roots.ndjson
mapfile -t roots < <(awk '/^#print axioms / {print $3}' verification/Check.lean)
(( ${#roots[@]} > 0 ))
printf 'Exporting %d declarations with their dependencies\n' "${#roots[@]}"
lake env leanexport ScalarSTLC -- "${roots[@]}" > "$file"
test -s "$file"
head -n 1 "$file"
printf 'Export size in bytes: '
wc -c < "$file"
for checker in leanchecker leanchecker-paranoid; do
  printf '%s --from-export\n' "$checker"
  lake env "$checker" --from-export "$file"
done
printf 'PASS both export replays\n'
