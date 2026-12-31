#!/bin/sh
# Check everything again:   sh verify.sh            all steps
#                           sh verify.sh STEP ...   only these steps: tables sources build axioms graphs
#                                                   controls kernels; the last four need the build
#
# Before the first run: `lake exe cache get`, which downloads the compiled Mathlib.  Python 3.10 or
# later is needed for all steps but build and axioms, and leanexport and nanoda_bin for the step
# kernels (see tools/kernels.py; set KERNELS=no to leave this step out).  With LEAN_NUM_THREADS=1 a
# Lean process needs up to 1.5 GB of memory besides the library files; everything takes about 25
# minutes.
set -eu
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" PYTHONDONTWRITEBYTECODE=1
A=../graphs/r12_14_1788
B=../graphs/r12_15_1884
mkdir -p .lake

tables() {
  echo "== the generated modules belong to the graph files"
  "$PYTHON" tools/make_tables.py paley --check
  "$PYTHON" tools/make_tables.py R1214 $A.txt ${A}_labels.txt 3 --check
  "$PYTHON" tools/make_tables.py R1215 $B.txt ${B}_labels.txt 4 --check
}

sources() {
  echo "== no unproved or unchecked statement in the sources"
  "$PYTHON" - <<'PY'
import re, sys
from pathlib import Path
bad = r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|csimp|ofReduceBool|skipKernelTC|debug)\b"
files = [f for d in ("RamseyBlocks", "R1214", "R1215", "RamseyIncrement")
         for f in [Path(d + ".lean"), *Path(d).rglob("*.lean")]]
for f in files:
    code = re.sub(r"/-.*?-/|--[^\n]*", "", f.read_text(encoding="utf-8"), flags=re.S)
    if re.search(bad, code):
        sys.exit(f"{f}: {re.search(bad, code).group()}")
print(len(files), "files")
PY
}

build() {
  echo "== build from source"
  rm -rf .lake/build
  lake build
}

axioms() {
  echo "== theorems and axioms"
  lake env lean Audit.lean | tee .lake/audit.txt
  [ "$(grep -c 'depends on axioms' .lake/audit.txt)" = 6 ]
  [ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' .lake/audit.txt)" = 6 ]
}

graphs() {
  echo "== the graphs of the theorems are the graph files"
  for g in "R1214 $A.txt" "R1215 $B.txt"; do
    set -- $g
    lake env lean --run Export.lean "$1" > .lake/export.txt
    cmp .lake/export.txt "$2"
    echo "$1: identical to $2"
    # control: with one character changed, the comparison must fail
    "$PYTHON" -c "s = open('.lake/export.txt').read(); i = s.index('\n') * 800 + 1700
open('.lake/export.txt', 'w').write(s[:i] + '10'[int(s[i])] + s[i + 1:])"
    if cmp -s .lake/export.txt "$2"; then echo "the comparison does not work"; exit 1; fi
  done
}

controls() {
  echo "== controls: changed data and changed claims, which Lean must reject"
  lake env "$PYTHON" tools/controls.py paley
  lake env "$PYTHON" tools/controls.py R1214 $A.txt ${A}_labels.txt 3
  lake env "$PYTHON" tools/controls.py R1215 $B.txt ${B}_labels.txt 4
}

kernels() {
  [ "${KERNELS:-yes}" = yes ] || return 0
  echo "== a second type checker"
  lake env "$PYTHON" tools/kernels.py R1214
  lake env "$PYTHON" tools/kernels.py R1215
}

[ $# -gt 0 ] || set -- tables sources build axioms graphs controls kernels
for step in "$@"; do
  case $step in
    tables | sources | build | axioms | graphs | controls | kernels) $step ;;
    *) sed -n '2,12p' "$0"; exit 2 ;;
  esac
done
echo "ALL CHECKS PASSED: $*"
