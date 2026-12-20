#!/usr/bin/env bash
# Run from any directory. Only the build directory of ScalarSTLC is cleaned.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p .lake/verification
printf 'Toolchain\n'
lake env lean --version
printf 'Mathlib at '
git -C .lake/packages/mathlib rev-parse HEAD
python3 - <<'PY'
import json
import pathlib
import subprocess

manifest = json.loads(pathlib.Path("lake-manifest.json").read_text())
for pkg in manifest["packages"]:
    directory = pathlib.Path(manifest["packagesDir"], pkg["name"])
    head = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
    if head != pkg["rev"]:
        raise SystemExit(f"Dependency revision mismatch in {directory}")
print(f'Checked {len(manifest["packages"])} pinned Git revisions')
PY

printf 'Cleaning ScalarSTLC only\n'
lake clean ScalarSTLC
if [[ -d .lake/build/lib/lean/ScalarSTLC || -f .lake/build/lib/lean/ScalarSTLC.olean ]]; then
    echo "Stale ScalarSTLC artifacts remain" >&2
    exit 1
fi
lake build
printf 'External statement and axiom checks\n'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true verification/Check.lean \
  | tee .lake/verification/axioms.log
python3 - <<'PY'
import pathlib
import re

spec = pathlib.Path("verification/Check.lean").read_text()
expected = re.findall(r"^#print axioms (\S+)$", spec, re.M)
log = pathlib.Path(".lake/verification/axioms.log").read_text()
found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
if not expected or [name for name, _ in found] != expected:
    raise SystemExit("Missing, duplicate or unexpected axiom report")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in found:
    deps = {dep.strip() for dep in report.split(",")}
    if not deps <= allowed:
        raise SystemExit(f"Unexpected axioms of {name}: {deps - allowed}")
print(f"Checked {len(found)} axiom reports")
PY

printf 'Transitive kernel dependencies of every local declaration\n'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true verification/Inspect.lean
printf 'Replaying each submodule over its imports in an isolated process\n'
lake env bash -eu -c '
  for file in ScalarSTLC/*.lean; do
    name=${file%.lean}
    leanchecker -v "${name//\//.}"
  done
'
printf 'Replaying the library and its imports in a fresh environment\n'
lake env leanchecker --fresh -v ScalarSTLC
printf 'PASS all checks\n'
