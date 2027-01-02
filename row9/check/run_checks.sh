#!/bin/sh
# The checks of this folder that do not need Lean.
#
# usage:  sh check/run_checks.sh          all graphs of cells.txt: SHA-256 values, expand.py, check_drawing.cpp
#         sh check/run_checks.sh plain    only the smallest graph: exhaustive search in the whole matrix, plain.cpp
#
# The last line is ALL CHECKS PASS.  Otherwise the exit code is not 0.
set -eu
cd "$(dirname "$0")/.."
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
grep -v '^#' cells.txt > "$W/cells"

if [ "${1:-}" = plain ]; then
    c++ -O3 -std=c++17 -o "$W/plain" check/plain.cpp
    sort -n -k2 "$W/cells" | head -n 1 > "$W/first"
    read -r s n a h sha < "$W/first"
    python3 check/expand.py "drawings/B$n.txt" "drawings/H$n.txt" "$W/matrix" | tee "$W/out"
    grep -q "$sha" "$W/out" || { echo "wrong SHA-256 value"; exit 1; }
    echo "== no 9 pairwise blue points"
    "$W/plain" "$W/matrix" 1 9 --symmetries
    echo "== no $s pairwise red points"
    "$W/plain" "$W/matrix" 0 "$s" --symmetries
    echo "R(9,$s) >= $((36 * n + 1)): ALL CHECKS PASS"
    exit 0
fi

(cd drawings && if command -v sha256sum > /dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi)
c++ -O3 -std=c++17 -o "$W/check_drawing" check/check_drawing.cpp
count=0
while read -r s n a h sha; do
    echo "== R(9,$s) >= $((36 * n + 1))"
    python3 check/expand.py "drawings/B$n.txt" "drawings/H$n.txt" | tee "$W/out"
    grep -q "$sha" "$W/out" || { echo "wrong SHA-256 value"; exit 1; }
    set --
    if [ "$h" = colours ]; then set -- "drawings/colours$n.txt"; fi
    "$W/check_drawing" "drawings/B$n.txt" "drawings/H$n.txt" "$a" "$@" > "$W/out" || { cat "$W/out"; exit 1; }
    cat "$W/out"
    grep -q "R(9,$s) >= $((36 * n + 1))" "$W/out" && grep -q '^CHECK: PASS$' "$W/out" || { echo "no PASS"; exit 1; }
    count=$((count + 1))
done < "$W/cells"
echo "$count graphs: ALL CHECKS PASS"
