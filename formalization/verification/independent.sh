#!/usr/bin/env bash
# Optional second implementation of the checker. Supply the path to the
# lean4lean executable built for the exact Lean release listed in lean-toolchain.
set -euo pipefail
if [[ $# -ne 1 ]]; then
  echo 'Usage: verification/independent.sh /absolute/path/to/lean4lean' >&2
  exit 2
fi
checker=$(realpath "$1")
test -x "$checker"
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p .lake/verification/verification
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true \
  -o .lake/verification/verification/Check.olean verification/Check.lean \
  > .lake/verification/independent-import.log
# Select one consumer module for --fresh. The ScalarSTLC prefix alone would
# select every submodule, while --fresh requires exactly one target.
lake env bash -eu -c '
  export LEAN_PATH="$PWD/.lake/verification:$LEAN_PATH"
  nice -n 12 "$1" --fresh verification.Check
' bash "$checker"
printf 'PASS lean4lean fresh replay\n'
