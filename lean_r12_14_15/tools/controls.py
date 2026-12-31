"""Controls: changed data and changed claims, which the kernel must reject.

    lake env python3 tools/controls.py NAME GRAPH LABELS K     (the arguments of make_tables.py)
    lake env python3 tools/controls.py paley

It needs the compiled modules (`lake build`).  Every kind of statement that the kernel evaluates is
stated again with a change that makes it false:

1. One bit of a table is changed, or one number in a claim.
2. The colour of one pair of vertices is changed so that a clique arises that must not exist, and the
   tables are changed accordingly.

The kernel must reject each changed statement, and it must accept its negation.
"""
import copy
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


# the two messages of `decide +kernel` for a false statement
REJECTED = r"\(kernel\) application type mismatch id \(Eq\.refl true\)|is false"


# ---------------------------------------------------------------- the files for Lean

class Controls:
    def __init__(self, module, namespaces, files):
        self.sources = "".join((here / f"{f}.lean").read_text(encoding="utf-8") for f in files)
        self.head = f"module\n\npublic import {module}\n\n@[expose] public section\n\n" \
                    f"open RamseyBlocks Search {namespaces}\n\nset_option Elab.async false\n\n"
        self.defs, self.false, self.true = {}, [], []

    def define(self, kind, base, **changes):
        """A copy of the structure `base` with changed fields.  A list of numbers stands for the bits
        that are changed."""
        name = f"{base}_{len(self.defs)}'"
        fields = []
        for field, value in changes.items():
            if isinstance(value, list):
                old = re.search(rf"^def {base} : {kind} where\n(?:  .*\n)*?  {field} := (\w+)$", self.sources, re.M)
                number = int(old.group(1), 0)
                for bit in value:
                    number ^= 1 << bit
                value = hex(number)
            fields.append(f"{field} := {value}")
        self.defs[name] = f"def {name} : {kind} := {{ {base} with {', '.join(fields)} }}\n"
        return name

    def statement(self, title, text):
        self.false.append((title, "", text, f"theorem no_{len(self.false)} : ¬({text}) :="))

    def field(self, title, structure, field):
        """The field of the structure, as a statement on its own."""
        self.false.append((title, f" (h : {structure})", f"type_of% h.{field}",
                           f"theorem no_{len(self.false)} (h : {structure}) : ¬(type_of% h.{field}) :="))

    def compile(self, theorems, size=8):
        """The error for each of these theorems, or None.  Each process of Lean gets only `size` of
        them, because it does not return all of its memory after a theorem."""
        return [e for k in range(0, len(theorems), size) for e in self.compile_group(theorems[k:k + size])]

    def compile_group(self, theorems):
        work.mkdir(parents=True, exist_ok=True)
        used = set(re.findall(r"\w+_\d+'", " ".join(theorems)))
        text, starts = self.head + "".join(self.defs[x] for x in self.defs if x in used), []
        for theorem in theorems:
            starts.append(text.count("\n") + 1)
            text += f"{theorem} by decide +kernel\n"
        path = work / "Control.lean"
        path.write_text(text, encoding="utf-8")
        r = subprocess.run(["lean", str(path)], capture_output=True, text=True)
        errors = dict.fromkeys(starts)
        for m in re.finditer(r"^\S*?:(\d+):\d+: error.*?:(.*?)(?=^\S*?:\d+:\d+: |\Z)", r.stdout + r.stderr,
                             re.M | re.S):
            errors[int(m.group(1))] = " ".join(m.group(2).split())
        if set(errors) != set(starts) or (r.returncode and not any(errors.values())):
            sys.exit(f"unexpected error: {(r.stdout + r.stderr)[:3000]}")
        return [errors[x] for x in starts]

    def run(self):
        rejected = self.compile([f"theorem yes_{k}{args} : {text} :="
                                 for k, (_, args, text, _) in enumerate(self.false)])
        accepted = self.compile([x[3] for x in self.false])
        fine = self.compile([f"theorem fine_{k} : {x} :=" for k, x in enumerate(self.true)], 1)
        good = 0
        for (title, _, _, _), no, yes in zip(self.false, rejected, accepted):
            ok = no is not None and re.search(REJECTED, no) and yes is None
            good += bool(ok)
            print(f"{'ok   ' if ok else 'WRONG'} {title}")
            if not ok:
                print("     ", (no or "accepted")[:300], "|", (yes or "")[:300])
        others = [x for x, e in zip(self.true, fine) if e is not None]
        print(f"{good} of {len(self.false)} changed statements are rejected and their negations accepted; "
              f"{len(self.true) - len(others)} of {len(self.true)} other statements about the changed "
              f"graphs accepted")
        shutil.rmtree(work, ignore_errors=True)
        return good == len(self.false) and not others


# ---------------------------------------------------------------- cliques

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


def new_clique(row, pairs, allowed, size):
    """The first of the pairs that are not joined whose common neighbours in the set `allowed` contain a
    clique with size - 2 vertices."""
    for i, j in pairs:
        if not row[i] >> j & 1 and clique(row, row[i] & row[j] & allowed, size - 2) is not None:
            return i, j
    return None


def failing_part(rows, row, non, t):
    """The number of the first part that fails for these rows."""
    search = mt.Search(row, non)
    for k, (_, (x, y), (u, v)) in enumerate(rows.parts("")):
        for i in range(x, y):
            if any(not ok and u <= w < v for w, ok in search.branch(t + 1, row[i] >> i + 1 << i + 1)):
                return k
    raise AssertionError("no part fails")


# ---------------------------------------------------------------- searches in an induced subgraph

def entry(n, i, j):
    """The bit for the vertices i and j in a table by code with rows of n bits."""
    return (n + mt.TAG) * pow(2, i + mt.TAG, mt.modulus(n)) + mt.TAG + j


def tables_of_induced(c, name, hood, checks):
    """Changes of the tables of an `Induced`.  `checks(name)` is the structure with the checks."""
    m = hood.m
    for field, table, bit in (("row_spec", "rowT", entry(m, 5, 2)), ("row_spec", "rowT", entry(m, 3, 8)),
                              ("row_self", "rowT", entry(m, 6, 6)), ("non_row", "nonT", entry(m, 4, 9)),
                              ("bit_row", "bitT", entry(m, 7, 7))):
        new = c.define("Induced", name, **{table: [bit]})
        c.field(f"{name}: bit {bit} of {table} changed: {field}", checks(new), field)


def search_of_induced(c, name, hood, t, checks=None):
    """The colour of a pair is changed so that a clique with t + 2 vertices arises."""
    m = hood.m
    pair = new_clique(hood.row, ((i, j) for i in range(m) for j in range(i)), -1, t + 2)
    if pair is None or not checks:
        # the set contains a clique with t + 1 vertices
        k = failing_part(hood.rows, hood.row, hood.non, t - 1)
        c.statement(f"{name}: no clique with {t + 1} vertices: part {k + 1}",
                    list(hood.rows.parts(f"{name}.rowTest {t - 1}"))[k][0])
    if pair is None:
        print(f"note: no single pair makes a clique with {t + 2} vertices in {name}")
        return
    i, j = pair
    row, non = list(hood.row), list(hood.non)
    for x, y in ((i, j), (j, i)):
        row[x] ^= 1 << y
        non[x] ^= 1 << y
    both = [entry(m, i, j), entry(m, j, i)]
    new = c.define("Induced", name, rowT=both, nonT=both)
    title = f"{name}: pair {i} {j} joined, a clique with {t + 2} vertices"
    if checks:
        c.field(title, checks(new), "rows")
    else:
        k = failing_part(hood.rows, row, non, t)
        c.statement(f"{title}: part {k + 1}", list(hood.rows.parts(f"{new}.rowTest {t}"))[k][0])


# ---------------------------------------------------------------- the Paley graph

def paley_controls():
    c = Controls("RamseyBlocks.PaleySearch", "", ["RamseyBlocks/PaleySearch"])
    hood = mt.paley()
    tables_of_induced(c, "paleyHood", hood, lambda x: f"{x}.Checks paleyB")
    for title, bit, text in (
            ("every common neighbour is listed", 11 * 40, "∀ w < 797, isSq w = true → "
             "isSq ((w + 796) % 797) = true → ∃ i < {0}.m, {0}.hood i = w"),
            ("the vertices are below 797", 11 * 40 + 10, "∀ i < {0}.m, {0}.hood i < 797")):
        new = c.define("Induced", "paleyHood", hoodT=[bit])
        c.statement(f"paleyHood: bit {bit} of hoodT changed: {title}", text.format(new))
    search_of_induced(c, "paleyHood", hood, 6)
    return c.run()


# ---------------------------------------------------------------- one colouring

def recoloured(core, i, j):
    """The colouring with the other colour between the positions i and j."""
    new = copy.copy(core)
    new.red, new.blue = list(core.red), list(core.blue)
    for x, y in ((i, j), (j, i)):
        new.red[x] ^= 1 << y
        new.blue[x] ^= 1 << y
    new.derive()
    return new


def colouring_controls(name, graph, labels, k):
    core = mt.Core(graph, labels, k)
    n, a, b, h = core.n, core.a, core.b, core.block.h
    c = Controls(f"{name}.Checks", f"Data {name}",
                 [f"{name}/{x}" for x in ("Tables", "Valid", "Exact", "Block", "Checks")])
    sources = " ".join(c.sources.split())

    def changed(title, text, data="data", tables="tables", old=None):
        """A changed statement; without the change it must be one of the statements in the sources."""
        original = (old or text).replace(data, "data").replace(tables, "tables")
        assert f": {original} := by decide +kernel" in sources, original
        c.statement(title, text)

    # 1. the data
    def data(**bits):
        return c.define("Data", "data", **bits)

    for x, y in core.pair_cuts:
        new = data(rowT=[n * (x + 9) + 3])
        changed(f"bit {x + 9} 3 of the red rows changed: symmetry of the rows {x} to {y - 1}",
                f"Rows {new}.symmRow {x} {y}", new)
    num = core.nums
    step = next(d for d in range(11) if not num[39] < num[40] ^ 1 << d < num[41])
    above, high = next((f, d) for f in range(n) for d in range(9) if core.pos[f] ^ 1 << d >= n)
    outside = next(d for d in range(11) if core.typ[a + 2] ^ 1 << d not in core.sigma)
    for title, field, bits in (
            ("the number of vertex 5 is in sigma", "num_lt", dict(sigma=[num[5]])),
            (f"bit {step} of the number of vertex 40 changed", "num_step", dict(outT=[11 * 40 + step])),
            (f"core vertex {above} has a position above {n - 1}", "pos_lt", dict(posT=[9 * above + high])),
            ("position 0 has the type of a constant blue vertex", "typ_red", dict(typT=[0])),
            (f"bit {outside} of the type of position {a + 2} changed", "typ_copy",
             dict(typT=[11 * (a + 2) + outside])),
            (f"position {b + 3} has the type of a constant red vertex", "typ_blue",
             dict(typT=[11 * (b + 3)])),
            ("position 9 joined to itself", "row_irrefl", dict(rowT=[n * 9 + 9])),
            ("more constant red vertices than positions below b", "a_le", dict(a=b + 1)),
            ("b is larger than n", "b_le", dict(b=n + 1))):
        c.field(f"{title}: {field}", f"{data(**bits)}.Valid", field)
    new = data(posT=[9 * 7])
    c.statement("core vertex 7 has the position of another one: pos_inv",
                f"∀ f < {new}.n, (order >>> (9 * {new}.pos f)) &&& 511 = f")

    # 2. the tables
    def tables(**bits):
        return c.define("Tables", "tables", **bits)

    for table, i, j, field in (("redT", 7, 8, "nb_row"), ("blueT", 50, 18, "nb_row"),
                               ("bitT", 90, 90, "bt_row")):
        c.field(f"bit {i} {j} of {table} changed: {field}",
                f"data.Neighbours {tables(**{table: [entry(n, i, j)]})}", field)
    for colour, table in ((1, "upRT"), (0, "upBT")):
        i = next(i for i in range(a, b) if core.up[colour][i])
        j = next(mt.bits(core.up[colour][i]))
        new = tables(**{table: [entry(n, i, j)]})
        changed(f"the item {i} {j} is not in {table}", "∀ c : Bool, ∀ i < data.b, ∀ j < data.b, i ≤ j → "
                f"data.itemB c i j = true → mem (data.up {new} c (code {new}.p i)) j = true", tables=new)

    # 3. the constant blue vertices
    block = core.block
    d = next(d for d in range(1, h) if block.sub(0, d) != d)
    for title, field, bits in (("one difference changed", "conn_symm", dict(conn=[d])),
                               ("b = 0", "b_pos", dict(b=0)), ("c = 0", "c_pos", dict(c=0))):
        c.field(f"block: {title}: {field}", f"{c.define('Cayley', 'block', **bits)}.Checks hood", field)
    new = c.define("Induced", "hood", hoodT=[11 * 3])
    c.field("hood: vertex 3 changed: hood_spec", f"block.Checks {new}", "hood_spec")
    tables_of_induced(c, "hood", block.hood, lambda x: f"block.Checks {x}")
    search_of_induced(c, "hood", block.hood, 9)

    # 4. the exceptional sets
    index = 0
    for colour, m in ((1, 1), (0, k)):
        flag, first = str(bool(colour)).lower(), True
        for L, hood in core.sets[colour]:
            index += 1
            t, name_ = 9 + m - len(L), f"hood_{index}"
            checks = lambda x, L=list(L), t=t: f"data.ExactChecks {flag} {10 + m} {L} {x} {t}"
            search_of_induced(c, name_, hood, t, checks)
            if not first:
                continue
            first = False
            tables_of_induced(c, name_, hood, checks)
            top = next((i, d) for i, x in enumerate(hood.hood) for d in range(11) if x ^ 1 << d >= 1596 + n)
            new = c.define("Induced", name_, hoodT=[11 * top[0] + top[1]])
            c.field(f"{name_}: vertex {top[0]} has a number above {1595 + n}: hood_lt", checks(new), "hood_lt")
            new = c.define("Induced", name_, hoodT=[11 * 3])
            c.field(f"{name_}: vertex 3 changed: hood_spec", checks(new), "hood_spec")
            c.field(f"{name_}: position {n} in the list: list_lt", checks(name_, [n, *L[1:]]), "list_lt")
            c.field(f"{name_}: one vertex more: size", checks(name_, t=t + 1), "size")

    # 5. the labels
    for x, y in core.pair_cuts:
        found = None
        for i in range(max(x, a), y):
            for e in range(8):
                if max(core.lab[i], core.lab[i] ^ 1 << e) >= h:
                    continue
                new = copy.copy(core)
                new.lab = list(core.lab)
                new.lab[i] ^= 1 << e
                new.derive()
                # a red pair i, j with j < i that is a hit now, and was none before
                bad = [j for j in range(i) if new.hit[j] >> i & 1 and not core.hit[j] >> i & 1]
                if bad:
                    found = i, e
                    break
            if found:
                break
        i, e = found
        new = tables(labT=[9 * i + e])
        changed(f"bit {e} of the label of position {i} changed: rows {x} to {y - 1}",
                f"Rows (data.labRow {new} block.h block.red) {x} {y}", tables=new)
    i = next(i for i in range(n) if core.hit[i])
    j = next(mt.bits(core.hit[i]))
    x, y = next((x, y) for x, y in core.pair_cuts if x <= j < y)
    new = tables(hitT=[entry(n, i, j)])
    changed(f"the hit {i} {j} is not in the table", f"Rows (data.labRow {new} block.h block.red) {x} {y}",
            tables=new)
    new = tables(labT=[9 * (b + 5) + 8])
    changed(f"position {b + 5} has a label above {h}",
            f"∀ i < data.n, data.b ≤ i → {new}.lab i < block.h", tables=new)

    # 6. smaller claims
    x, y = 0, core.side_cuts[-1][1]
    search = mt.Search(core.blue, core.red)
    side = ((1 << n) - 1) >> b << b
    w = next(w for w, ok in search.branch(k, side) if not ok)
    c.statement(f"the constant blue vertices contain no blue clique with {k} vertices",
                f"data.sidePiece tables {k - 1} {w} {w + 1} = true")
    for colour, m in ((1, 1), (0, k)):
        word, flag = ("red", "true") if colour else ("blue", "false")
        less = core.recursion(colour)
        less.k = m - 1
        full = core.recursion(colour)
        for title, r, sets, claim, known in (
                (f"{word} cliques with at most {m - 1} vertices to delete", less, core.sets[colour], m - 1,
                 f"(exceptions {word}Sets)"),
                (f"{word} cliques without the exceptional sets", full, [], m, "(exceptions [])")):
            masks = [sum(1 << i for i in L) for L, _ in sets]
            for x, y in core.item_cuts[colour]:
                for u in range(x, y):
                    r.row_cost(u)
                if any(all(W & mask != mask for mask in masks) for W in r.failing):
                    changed(f"{title}: rows {x} to {y - 1}",
                            f"Rows (data.itemsRow tables {flag} {claim} {known}) {x} {y}",
                            old=f"Rows (data.itemsRow tables {flag} {m} (exceptions {word}Sets)) {x} {y}")
                    break

    # 7. graphs with a clique that must not exist
    def recolour(i, j, colour):
        new = recoloured(core, i, j)
        sparse = lambda old, now: [entry(n, x, y) for x in range(n) for y in mt.bits(old[x] ^ now[x])]
        D = data(rowT=[n * i + j, n * j + i])
        T = tables(redT=sparse(core.red, new.red), blueT=sparse(core.blue, new.blue),
                   upRT=sparse(core.up[1], new.up[1]), upBT=sparse(core.up[0], new.up[0]),
                   hitT=sparse(core.hit, new.hit))
        # the changed tables belong to the changed graph
        x, y = next((x, y) for x, y in core.pair_cuts if x <= max(i, j) < y)
        c.true += [f"Rows {D}.symmRow {x} {y}", f"Rows ({D}.labRow {T} block.h block.red) {x} {y}",
                   f"∀ i < {D}.n, {D}.nb {T} {str(bool(colour)).lower()} (code {T}.p i) >>> 52 = "
                   + (f"{D}.row i" if colour else f"{D}.row i ^^^ (2 ^ {D}.n - 1) ^^^ 2 ^ i")]
        return new, D, T, f"positions {i} and {j} made {'red' if colour else 'blue'}"

    everything = (1 << n) - 1
    pairs = lambda I, J: ((i, j) for i in I for j in J if i != j)
    # a red clique with a constant blue vertex
    i, j = new_clique(core.red, pairs(range(b), range(b, n)), everything, 12)
    new, D, T, title = recolour(i, j, 1)
    search = mt.Search(new.red, new.blue)

    def hit_row(i):
        X = new.red[i]
        for j in mt.bits(new.hit[i]):
            X &= ~(1 << j)
            if not search.no_clique(10, X & new.red[j]):
                return False
        return True
    x, y = next((x, y) for x, y in core.hit_cuts if not all(map(hit_row, range(x, y))))
    changed(f"{title}, a red K_12 with a constant blue vertex: hits, rows {x} to {y - 1}",
            f"Rows ({D}.hitRow {T}) {x} {y}", D, T)
    # a blue clique with a constant red vertex
    if a:
        i, j = new_clique(core.blue, pairs(range(a), range(n)), everything, 11 + k)
        new, D, T, title = recolour(i, j, 0)
        part = failing_part(core.blue_rows, new.blue, new.red, 9 + k)
        text = list(core.blue_rows.parts(f"{D}.blueRow {T} {k}"))[part][0]
        changed(f"{title}, a blue K_{11 + k} with a constant red vertex: part {part + 1}", text, D, T)
    # cliques with vertices outside the core
    for colour, m, others in ((1, 1, range(b, n)), (0, k, range(a))):
        word, flag = ("red", "true") if colour else ("blue", "false")
        row = core.whole[colour]
        allowed = ~sum(1 << 1596 + i for i in others)
        masks = [sum(1 << i for i in L) for L, _ in core.sets[colour]]
        inner = range(a, b)
        for i, j in pairs(inner, inner):
            if j < i or new_clique(row, [(1596 + i, 1596 + j)], allowed, 11 + m) is None:
                continue
            r = recoloured(core, i, j).recursion(colour)
            for x, y in core.item_cuts[colour]:
                for u in range(x, y):
                    r.row_cost(u)
                if r.failing:
                    break
            if any(all(W & mask != mask for mask in masks) for W in r.failing):
                break
        new, D, T, title = recolour(i, j, colour)
        changed(f"{title}, a {word} K_{11 + m} without constant vertices of the other colour: "
                f"rows {x} to {y - 1}",
                f"Rows ({D}.itemsRow {T} {flag} {m} (exceptions {word}Sets)) {x} {y}", D, T)
    return c.run()


if __name__ == "__main__":
    if sys.argv[1:] == ["paley"]:
        done = paley_controls()
    elif len(sys.argv) == 5:
        done = colouring_controls(*sys.argv[1:4], int(sys.argv[4]))
    else:
        sys.exit(__doc__)
    print("ALL CONTROLS AS EXPECTED" if done else "SOME CONTROL IS WRONG")
    sys.exit(not done)
