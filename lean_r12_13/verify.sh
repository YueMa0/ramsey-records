#!/bin/sh
# Check everything again:   sh verify.sh GRAPH
#
# GRAPH is the graph file: 1706 lines of 1706 characters, 1 = red.
#
# Before the first run: `lake exe cache get`, which downloads the compiled Mathlib.  Python 3.10 or
# later is needed for steps 1, 2, 5, 6 and 7, and leanexport and nanoda_bin for step 7 (see
# tools/kernels.py; set KERNELS=no to leave this step out).  One Lean process runs at a time, with
# up to 2 GB of memory; everything takes about 10 minutes.
set -eu
[ $# = 1 ] || { sed -n '2,10p' "$0"; exit 2; }
GRAPH=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" PYTHONDONTWRITEBYTECODE=1
mkdir -p .lake

echo "== 1. the tables belong to the graph file"
"$PYTHON" tools/make_tables.py "$GRAPH" --check

echo "== 2. no unproved or unchecked statement in the sources"
"$PYTHON" - <<'PY'
import re, sys
from pathlib import Path
bad = r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|csimp|skipKernelTC|debug)\b"
files = [f for d in ("R1213", "RamseyIncrement")
         for f in [Path(d + ".lean"), *Path(d).rglob("*.lean")]]
for f in files:
    code = re.sub(r"/-.*?-/|--[^\n]*", "", f.read_text(encoding="utf-8"), flags=re.S)
    if re.search(bad, code):
        sys.exit(f"{f}: {re.search(bad, code).group()}")
print(len(files), "files")
PY

echo "== 3. build from source"
rm -rf .lake/build
lake build

echo "== 4. theorems and axioms"
lake env lean Audit.lean | tee .lake/audit.txt
[ "$(grep -c 'depends on axioms' .lake/audit.txt)" = 3 ]
[ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' .lake/audit.txt)" = 3 ]

echo "== 5. the graph of the theorem is the graph file"
lake env lean --run Export.lean > .lake/export.txt
cmp .lake/export.txt "$GRAPH"
echo "identical"
# control: with one character changed, the comparison must fail
"$PYTHON" -c "s = open('.lake/export.txt').read(); i = 1707 * 800 + 900
open('.lake/export.txt', 'w').write(s[:i] + '10'[int(s[i])] + s[i + 1:])"
if cmp -s .lake/export.txt "$GRAPH"; then echo "the comparison does not work"; exit 1; fi
rm .lake/export.txt .lake/audit.txt

echo "== 6. controls"
lake env "$PYTHON" tools/controls.py "$GRAPH"

if [ "${KERNELS:-yes}" = yes ]; then
  echo "== 7. a second type checker"
  lake env "$PYTHON" tools/kernels.py
fi
echo "ALL CHECKS PASSED"
