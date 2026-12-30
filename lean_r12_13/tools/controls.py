"""Controls: changed data and changed claims, which the kernel must reject.

    lake env python3 tools/controls.py GRAPH

It needs the compiled modules (`lake build`).  Three kinds of changes:

1. Claims.  One number in a true claim is changed.
2. Tables.  One bit of one table is changed, and the module that checks this table is compiled again
   up to the theorem that does it.
3. Graphs.  The colour of one pair of core vertices is changed so that the core contains a red K_12
   or a blue K_13.  The tables are generated again, and Core.lean and the module with the search are
   compiled again.

In every case the script names the theorems that may fail.  At least one of them must fail, nothing
else may fail, and the kernel must accept the negation of each theorem that failed.
"""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
import make_tables as mt

here = Path(__file__).resolve().parent.parent
work = here / ".lake" / "controls"
N = mt.NC
R, B = mt.NS, mt.NS + 1
FULL = (1 << N) - 1
END = "\n\nend R1213\nend RamseyIncrement\n"
good = True


# ---------------------------------------------------------------- compiling

def lean(path, first=None):
    """Compile a file.  The names of the theorems with an error, and the output."""
    env = dict(os.environ)
    out = []
    if first:
        env["LEAN_PATH"] = f"{first}{os.pathsep}{env['LEAN_PATH']}"
        out = ["-o", path.with_suffix(".olean"), "-i", path.with_suffix(".ilean")]
    r = subprocess.run(["lean", *map(str, out), str(path)], cwd=path.parent, env=env,
                       capture_output=True, text=True)
    text = r.stdout + r.stderr
    lines = path.read_text(encoding="utf-8").split("\n")
    failed = set()
    for m in re.finditer(r"^\S*?:(\d+):\d+: error", text, re.M):
        above = [re.match(r"theorem\s+([\w.]+)", x) for x in lines[:int(m.group(1))]]
        failed.add(next((x.group(1) for x in reversed(above) if x), "?"))
    if r.returncode and not failed:
        failed.add("?")
    return failed, text


def negated(text, theorem):
    """The file up to the theorem, with the negation of the theorem in its place.  The other checks
    of the file are left out."""
    m = re.search(rf"^theorem {theorem} : (.*?) :=\s+by\s+decide \+kernel", text, re.M | re.S)
    head = re.sub(r"by\s+decide \+kernel", "sorry", text[:m.start()])
    return f"{head}theorem {theorem} : ¬({m.group(1)}) := by decide +kernel\n"


def check(name, path, text, expected, first=None, end=END):
    global good
    path.write_text(text, encoding="utf-8")
    failed, out = lean(path, first)
    ok = failed and failed <= set(expected)
    if ok:
        for theorem in failed:
            path.write_text(negated(text, theorem) + end, encoding="utf-8")
            wrong, out = lean(path, first)
            ok = ok and not wrong
    good &= bool(ok)
    print(f"{'ok   ' if ok else 'WRONG'} {name}: " +
          (f"false: {', '.join(sorted(failed))}" if failed else "accepted"), flush=True)
    if not ok:
        print(out[:2000])


def must_compile(d, module, text):
    path = d / "R1213" / f"{module}.lean"
    path.write_text(text, encoding="utf-8")
    failed, out = lean(path, d)
    if failed:
        sys.exit(f"unexpected error in {module}: {out[:2000]}")


def source(module):
    return (here / "R1213" / f"{module}.lean").read_text(encoding="utf-8")


def module_dir(name):
    """A directory with the compiled modules that do not depend on the tables of the core."""
    d = work / name
    shutil.rmtree(d, ignore_errors=True)
    (d / "R1213").mkdir(parents=True)
    built = next(Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)
                 if (Path(p) / "R1213" / "Search.olean").exists())
    for module in ("Search", "Cover"):
        for f in (built / "R1213").glob(module + ".*"):
            shutil.copy(f, d / "R1213" / f.name)
    return d


# ---------------------------------------------------------------- 1. claims

def changed_claims():
    claims = [
        ("red cliques with a constant blue vertex have at most 10 vertices",
         "chunk 149 (nb true) (nb false) bt 10 full (cst false) 0 140 = true"),
        ("blue cliques with a constant red vertex have at most 11 vertices",
         "chunk 149 (nb false) (nb true) bt 11 full (cst true) 0 140 = true"),
        ("no red clique contains an item", "itemsFrom true 0 (range 0 140) = true"),
        ("no blue clique contains two disjoint items", "itemsFrom false 1 (range 0 140) = true"),
        ("N(0) ∩ N(1) in the Paley graph has no K_7",
         "chunk 211 hoodRow hoodNon hoodBit 6 hoodFull hoodFull 0 198 = true"),
        ("the colour between sigma vertices 2 and 5 changed",
         "∀ p < 30, ∀ q < 30, (((sigRLit ^^^ 2 ^ 65 ^^^ 2 ^ 152) >>> (30 * p)) &&& (2 ^ 30 - 1))"
         ".testBit q = mathonB (sigNum p) (sigNum q)"),
        ("sigma vertex 7 has number 81 instead of 80",
         "∀ p < 30, ∀ q < 30, (sigR p).testBit q ="
         " mathonB ((sigNums.set 7 81).getD p 0) ((sigNums.set 7 81).getD q 0)"),
    ]
    work.mkdir(parents=True, exist_ok=True)
    for name, claim in claims:
        text = "import R1213.Graph\nopen RamseyIncrement.R1213 RamseyIncrement.R1213.Search\n" \
               f"theorem the_claim : {claim} := by decide +kernel\n"
        check(f"claim: {name}", work / "Claim.lean", text, ["the_claim"], end="")


# ---------------------------------------------------------------- 2. tables

def entry(i, j, width=192, p=149):
    """The bit for vertices i and j in the tables for the searches."""
    return width * pow(2, i + mt.TAG, p) + mt.TAG + j


def changed_tables():
    hood = lambda i, j: entry(i, j, 250, 211)
    for data, module, table, bit, theorem in [
            ("Tables", "Core", "rowRLit", 140 * 5 + 3, "rowR_symm_lt"),
            ("Tables", "Core", "redT", entry(7, 8), "nb_row"),
            ("Tables", "Core", "blueT", entry(100, 18), "nb_row"),
            ("Tables", "Core", "bitT", entry(90, 90), "bt_row"),
            ("Tables", "Core", "upRT", entry(20, 48), "up_row"),
            ("Tables", "Core", "upBT", entry(20, 48), "up_row"),
            ("Tables", "Core", "itemRT", entry(2, 1), "item_rows_1"),
            ("Tables", "Core", "itemRT", entry(132, 1), "item_rows_2"),
            ("Tables", "Core", "itemBT", entry(2, 1), "item_rows_3"),
            ("Tables", "Core", "itemBT", entry(90, 1), "item_rows_4"),
            ("Tables", "Core", "vtLit", 5 * 3, "item_rows_1"),
            ("Tables", "Core", "constRT", mt.TAG + 89, "cst_spec"),
            ("Tables", "Core", "constBT", mt.TAG + 131, "cst_spec"),
            ("Tables", "Core", "sigRLit", 30 * 2 + 5, "sigR_symm"),
            ("PaleyTables", "PaleyClique", "hoodVLit", 10 * 40, "hood_rows_2"),
            ("PaleyTables", "PaleyClique", "hoodPosLit", 8 * mt.HOOD[7], "hoodPos_spec"),
            ("PaleyTables", "PaleyClique", "hoodRowT", hood(170, 9), "hood_rows_6"),
            ("PaleyTables", "PaleyClique", "hoodNonT", hood(11, 150), "hoodNon_row"),
            ("PaleyTables", "PaleyClique", "hoodBitT", hood(12, 12), "hoodBit_row")]:
        d = module_dir("table")
        tables, checks = source(data), source(module)
        m = re.search(rf"^def {table} : ℕ := (0x[0-9a-f]+)$", tables, re.M)
        value = hex(int(m.group(1), 16) ^ 1 << bit)
        must_compile(d, data, tables[:m.start(1)] + value + tables[m.end(1):])
        # the module up to the theorem, without the other checks
        start = checks.index(f"theorem {theorem} ")
        text = re.sub(r"by\s+decide \+kernel", "sorry", checks[:start])
        text += checks[start:checks.index("\n\n", start)] + END
        check(f"bit {bit} of {table} changed", d / "R1213" / f"{module}.lean", text, [theorem],
              first=d)
        shutil.rmtree(d)


# ---------------------------------------------------------------- 3. graphs

def clique(row, P, k):
    """A clique with k vertices in the set P, or None."""
    if k == 0:
        return []
    # greedy colouring: a vertex with a colour below k ends the search
    left, order, c = P, [], 0
    while left:
        c, Q = c + 1, left
        while Q:
            i = (Q & -Q).bit_length() - 1
            left ^= 1 << i
            Q &= ~(1 << i) & ~row[i]
            order.append((i, c))
    for i, c in reversed(order):
        if c < k:
            return None
        K = clique(row, P & row[i], k - 1)
        if K is not None:
            return [i] + K
        P ^= 1 << i
    return None


def find_pair(red, typ, colour, size, constant):
    """A pair i, j that is not joined in `colour` (1 = red), and a set with `size` vertices that is
    a clique in `colour` as soon as the pair gets this colour.  If `constant`, then i or j is
    constant in the other colour; otherwise the set contains no such vertex."""
    row = red if colour else [FULL ^ red[i] ^ 1 << i for i in range(N)]
    other = B if colour else R
    allowed = sum(1 << i for i in range(N) if constant or typ[i] != other)
    for i in range(N):
        for j in range(i + 1, N):
            if row[i] >> j & 1 or (other in (typ[i], typ[j])) != constant:
                continue
            K = clique(row, row[i] & row[j] & allowed, size - 2)
            if K is not None:
                return i, j, [i, j] + K
    sys.exit("no such pair")


def changed_graphs(graph):
    G, _ = mt.read_graph(graph)
    typ = mt.types(G)
    red = [sum(1 << j for j in range(N) if G[mt.NV + i][mt.NV + j] == "1") for i in range(N)]
    items = ["items_red", "items_blue_1", "items_blue_2", "items_blue_3", "triangles_ok",
             "pentagons_ok"]
    for colour, size, constant in ((1, 12, True), (1, 12, False), (0, 13, True), (0, 13, False)):
        i, j, K = find_pair(red, typ, colour, size, constant)
        H = [list(r) for r in G]
        H[mt.NV + i][mt.NV + j] = H[mt.NV + j][mt.NV + i] = str(colour)
        assert len(set(K)) == size
        assert all(H[mt.NV + a][mt.NV + b] == str(colour) for a in K for b in K if a != b)
        name = f"core pair {i} {j} made " + ("red, a red K_12" if colour else "blue, a blue K_13")
        d = module_dir("graph")
        must_compile(d, "Tables", mt.core_tables(["".join(r) for r in H]))
        if constant:
            must_compile(d, "Core", source("Core"))
            module, part, parts = ("RedSearch", "red_part_", 10) if colour else \
                ("BlueSearch", "blue_part_", 2)
            check(name, d / "R1213" / f"{module}.lean", source(module),
                  [f"{part}{k + 1}" for k in range(parts)], first=d)
        else:
            check(name + " without constant vertices of the other colour",
                  d / "R1213" / "Core.lean", source("Core"), items, first=d)
        shutil.rmtree(d)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    changed_claims()
    changed_tables()
    changed_graphs(sys.argv[1])
    shutil.rmtree(work, ignore_errors=True)
    print("ALL CONTROLS AS EXPECTED" if good else "SOME CONTROL IS WRONG")
    sys.exit(not good)
