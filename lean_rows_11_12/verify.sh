#!/bin/sh
# Check everything again:   sh verify.sh            all steps
#                           sh verify.sh STEP ...   only these steps: tables sources build axioms graphs
#                                                   controls kernels; the last four need the build
#
# Before the first run: `lake exe cache get`, which downloads the compiled Mathlib.  Python 3.10 or
# later is needed for all steps, and leanexport and nanoda_bin for the step kernels (see
# tools/kernels.py; set KERNELS=no to leave this step out).  The variables, with their defaults:
#   LEAN_NUM_THREADS=1   the number of processes at the same time: of Lean in the build, and of the
#                        colourings in the steps controls and kernels.  Each of them needs up to 3 GB
#                        of memory; for Lean, 1 GB of it are library files that all processes share
#   NAMES=...            the colourings for the steps graphs, controls and kernels (default: all
#                        colourings of tools/cells.py)
# With one process at a time, the build takes about 2.5 hours, controls 40 minutes and kernels 2 hours;
# with two, the build takes about 80 minutes.
set -eu
cd "$(dirname "$0")"
export PYTHON="${PYTHON:-python3}" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cells() { "$PYTHON" -c "import sys; sys.path.insert(0, 'tools'); import cells; $1"; }
ALL=$(cells 'print(*cells.CELLS)')
NAMES=${NAMES:-$ALL}
mkdir -p .lake

tables() {
  echo "== the generated modules belong to the graph files"
  "$PYTHON" tools/make_tables.py all --check
}

sources() {
  echo "== no unproved or unchecked statement in the sources"
  "$PYTHON" - RamseyBlocks RamseyIncrement $ALL <<'PY'
import re, sys
from pathlib import Path
bad = r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|csimp|ofReduceBool|skipKernelTC|debug)\b"
files = [f for d in sys.argv[1:] for f in [Path(d + ".lean"), *Path(d).rglob("*.lean")]]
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
  set -- $ALL
  [ "$(grep -c 'depends on axioms' .lake/audit.txt)" = $((3 * $#)) ]
  [ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' .lake/audit.txt)" = $((3 * $#)) ]
}

graphs() {
  echo "== the graphs of the theorems are the graph files"
  for name in $NAMES; do
    graph=$(cells "print(cells.files('$name')[0])")
    lake env lean --run Export.lean "$name" > .lake/export.txt
    cmp .lake/export.txt "$graph"
    echo "$name: identical to $(basename "$graph")"
    # control: with one character changed, the comparison must fail
    "$PYTHON" -c "s = open('.lake/export.txt').read(); i = s.index('\n') * 800 + 1700
open('.lake/export.txt', 'w').write(s[:i] + '10'[int(s[i])] + s[i + 1:])"
    if cmp -s .lake/export.txt "$graph"; then echo "the comparison does not work"; exit 1; fi
  done
}

# each SCRIPT NAME ...: tools/SCRIPT.py for each name, LEAN_NUM_THREADS of them at the same time
each() {
  script=$1; shift
  printf '%s\n' "$@" | LEAN_NUM_THREADS=1 xargs -P "$LEAN_NUM_THREADS" -n 1 sh -c '
    log=.lake/$0.$1.log; code=0
    lake env "$PYTHON" "tools/$0.py" "$1" > "$log" 2>&1 || code=$?
    echo "-- $0 $1, $(date +%H:%M:%S)"; cat "$log"; [ $code = 0 ]' "$script"
}

controls() {
  echo "== controls: changed data and changed claims, which Lean must reject"
  each controls paley $NAMES
}

kernels() {
  [ "${KERNELS:-yes}" = yes ] || return 0
  echo "== a second type checker"
  each kernels $NAMES
}

[ $# -gt 0 ] || set -- tables sources build axioms graphs controls kernels
for step in "$@"; do
  case $step in
    tables | sources | build | axioms | graphs | controls | kernels) $step ;;
    *) sed -n '2,16p' "$0"; exit 2 ;;
  esac
done
echo "ALL CHECKS PASSED: $*"
