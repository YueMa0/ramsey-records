"""Controls: changed data and changed claims, which the kernel must reject.

    lake env python3 tools/controls.py NAME ...        (paley, or a colouring of cells.py)

It needs the compiled modules (`lake build`).  Every kind of statement that the kernel evaluates is
stated again with a change that makes it false:

1. One bit of a table is changed, or one number in a claim.
2. The colour of one pair of vertices is changed so that a clique arises that must not exist, and the
   tables are changed accordingly.
3. One number in a final theorem is changed: the number of vertices, or a size of the cliques.

The kernel must reject each changed statement of the first two kinds, and it must accept its negation.
For the third kind, the proof must not fit the changed statement.
"""
import copy
import os
import re
import shutil
import subprocess
import sys
from itertools import combinations
from pathlib import Path

sys.dont_write_bytecode = True
import cells
import make_tables as mt

here = Path(__file__).resolve().parent.parent


# the two messages of `decide +kernel` for a false statement
REJECTED = r"\(kernel\) application type mismatch id \(Eq\.refl true\)|is false"


# ---------------------------------------------------------------- the files for Lean

class Controls:
    def __init__(self, module, lib, namespaces, files):
        self.sources = "".join((here / f"{f}.lean").read_text(encoding="utf-8") for f in files)
        self.work = here / ".lake" / "controls" / module
        self.head = f"module\n\npublic import {module}\n\n@[expose] public section\n\n" \
                    f"{lib.opened(f'Search {namespaces}')}\n\nset_option Elab.async false\n\n"
        self.defs, self.false, self.true, self.peak = {}, [], [], 0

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

    def misfits(self, module, statements):
        """The final theorems with changed numbers: (title, statement, proof), all to be rejected."""
        self.work.mkdir(parents=True, exist_ok=True)
        text, starts = f"import {module}\n\n", []
        for title, statement, proof in statements:
            starts.append(text.count("\n") + 1)
            text += f"example : {statement} := {proof}\n"
        path = self.work / "Final.lean"
        path.write_text(text, encoding="utf-8")
        p = subprocess.run(["lean", str(path)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        errors = {int(m.group(1)): m.group(2) for m in
                  re.finditer(r"^\S*?:(\d+):\d+: error[^:]*: *(.*)$", p.stdout, re.M)}
        if not set(errors) <= set(starts):
            sys.exit(f"unexpected error: {p.stdout[:3000]}")
        good = 0
        for start, (title, statement, _) in zip(starts, statements):
            ok = "mismatch" in errors.get(start, "").lower()
            good += ok
            print(f"{'ok   ' if ok else 'WRONG'} {title}")
        print(f"{good} of {len(statements)} final theorems with a changed number do not fit the proof")
        return good == len(statements)

    def compile(self, theorems, size=4):
        """The error for each of these theorems, or None.  Each process of Lean gets only `size` of
        them, and only one if it is about a recursion or a long search, because it does not return all
        of its memory after a theorem."""
        groups, free = [], 0
        for theorem in theorems:
            long = re.search(r"itemsRow|redRow|blueRow|hood_|orbit_", theorem)
            if long or not free:
                groups.append([])
                free = size
            groups[-1].append(theorem)
            free = 0 if long else free - 1
        return [e for group in groups for e in self.compile_group(group)]

    def compile_group(self, theorems):
        self.work.mkdir(parents=True, exist_ok=True)
        used = set(re.findall(r"\w+_\d+'", " ".join(theorems)))
        text, starts = self.head + "".join(self.defs[x] for x in self.defs if x in used), []
        for theorem in theorems:
            starts.append(text.count("\n") + 1)
            text += f"{theorem} by decide +kernel\n"
        path = self.work / "Control.lean"
        path.write_text(text, encoding="utf-8")
        with open(self.work / "output", "w+") as out:
            p = subprocess.Popen(["lean", str(path)], stdout=out, stderr=subprocess.STDOUT)
            _, status, usage = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
            out.seek(0)
            output = out.read()
        self.peak = max(self.peak, usage.ru_maxrss / (2 ** 20 if sys.platform == "darwin" else 2 ** 10))
        errors = dict.fromkeys(starts)
        for m in re.finditer(r"^\S*?:(\d+):\d+: error.*?:(.*?)(?=^\S*?:\d+:\d+: |\Z)", output,
                             re.M | re.S):
            errors[int(m.group(1))] = " ".join(m.group(2).split())
        if set(errors) != set(starts) or (p.returncode and not any(errors.values())):
            sys.exit(f"unexpected error: {output[:3000]}")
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
              f"graphs accepted; the largest process used {self.peak:.0f} MB with the library files")
        shutil.rmtree(self.work, ignore_errors=True)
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
    """The number of the first part that fails for these rows, or None."""
    search = mt.Search(row, non)
    for k, (_, (x, y), (u, v)) in enumerate(rows.parts("")):
        for i in range(x, y):
            if any(not ok and u <= w < v for w, ok in search.branch(t + 1, row[i] >> i + 1 << i + 1)):
                return k
    return None


# ---------------------------------------------------------------- searches in an induced subgraph

def entry(n, i, j):
    """The bit for the vertices i and j in a table by code with rows of n bits."""
    return (n + mt.TAG) * pow(2, i + mt.TAG, mt.modulus(n)) + mt.TAG + j


def tables_of_induced(c, name, hood, checks):
    """Changes of the tables of an `Induced`.  `checks(name)` is the structure with the checks."""
    m = hood.m
    for field, table, i, j in (("row_spec", "rowT", 5, 2), ("row_spec", "rowT", 3, 8), ("row_self", "rowT", 6, 6),
                               ("non_row", "nonT", 4, 9), ("bit_row", "bitT", 7, 7)):
        bit = entry(m, i % m, j % m)
        new = c.define("Induced", name, **{table: [bit]})
        c.field(f"{name}: bit {bit} of {table} changed: {field}", checks(new), field)


def search_of_induced(c, name, hood, t, checks=None):
    """The colour of a pair is changed so that a clique with t + 2 vertices arises."""
    m = hood.m
    pair = new_clique(hood.row, ((i, j) for i in range(m) for j in range(i)), -1, t + 2)
    if pair is None or not checks:
        # the largest cliques of the set have s + 2 vertices
        s = next(s for s in range(t - 1, -1, -1)
                 if failing_part(hood.rows, hood.row, hood.non, s) is not None)
        k = failing_part(hood.rows, hood.row, hood.non, s)
        c.statement(f"{name}: no clique with {s + 2} vertices: part {k + 1}",
                    list(hood.rows.parts(f"{name}.rowTest {s}"))[k][0])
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
    """The controls for the primes of the table PRIMES."""
    graphs = [mt.Mathon(p, t) for p, t in sorted(set(cells.PRIMES.values()))]
    return all([paley_controls_any(M) if M.lib.any_prime else paley_controls_797(M) for M in graphs])


def paley_controls_797(M):
    c = Controls("RamseyBlocks.PaleySearch", M.lib, "", ["RamseyBlocks/PaleySearch"])
    hood = M.paley()
    tables_of_induced(c, "paleyHood", hood, lambda x: f"{x}.Checks paleyB")
    for title, bit, text in (
            ("every common neighbour is listed", 11 * 40, "∀ w < 797, isSq w = true → "
             "isSq ((w + 796) % 797) = true → ∃ i < {0}.m, {0}.hood i = w"),
            ("the vertices are below 797", 11 * 40 + 10, "∀ i < {0}.m, {0}.hood i < 797")):
        new = c.define("Induced", "paleyHood", hoodT=[bit])
        c.statement(f"paleyHood: bit {bit} of hoodT changed: {title}", text.format(new))
    search_of_induced(c, "paleyHood", hood, 6)
    return c.run()


def paley_controls_any(M):
    p, t = M.p, M.t
    c = Controls(f"MathonBlocks.Paley{p}", M.lib, f"Paley{p}", [f"MathonBlocks/Paley{p}"])
    hood = M.paley()
    checks = lambda x: f"PaleyChecks {p} {x}"
    tables_of_induced(c, "hood", hood, checks)
    old, cuts = hood.hood[40], mt.in_parts(list(range(p)), mt.PAIRS)
    new = c.define("Induced", "hood", hoodT=[M.lib.num * 40])
    x, y = next((x, y) for x, y in cuts if x <= old < y)
    c.statement(f"vertex 40 changed: the common neighbour {old} is not listed: rows {x} to {y - 1}",
                f"Rows ({new}.listed {p}) {x} {y}")
    new = c.define("Induced", "hood", hoodT=[M.lib.num * 41 - 1])
    c.field(f"vertex 40 has a number above {p - 1}: hood_lt", checks(new), "hood_lt")
    search_of_induced(c, "hood", hood, t - 3)
    print(f"The Paley graph with {p} vertices")
    return c.run()


# ---------------------------------------------------------------- one colouring

def recoloured(core, i, j):
    """The colouring with the other colour between the positions i and j."""
    new = copy.copy(core)
    new.red, new.blue = list(core.red), list(core.blue)
    for x, y in ((i, j), (j, i)):
        new.red[x] ^= 1 << y
        new.blue[x] ^= 1 << y
    new.make_items()
    return new


def outside_clique(core, colour, m, others):
    """Two copies such that a clique with t + 2 + m vertices arises if the colour between them is changed,
    without the positions `others`, and a part of the recursion in which the bound fails for a set
    that belongs to this clique."""
    masks = [sum(1 << i for i in L) for L, _ in core.sets[colour]]
    for i, j in combinations(range(core.a, core.b), 2):
        x, y = core.M.size + i, core.M.size + j
        if core.whole[colour][x] >> y & 1:
            continue
        row = dict(core.whole[colour])
        row[x] ^= 1 << y
        row[y] ^= 1 << x
        r = recoloured(core, i, j).recursion(colour)
        for first, last in core.item_cuts[colour]:
            for u in range(first, last):
                r.row_cost(u)
            for W in r.failing:
                joint = ~sum(1 << core.M.size + i for i in others)
                for w in mt.bits(W):
                    joint &= row[core.M.size + w]
                if (all(W & mask != mask for mask in masks)
                        and clique(row, joint, core.M.t + 2 + m - W.bit_count()) is not None):
                    return i, j, first, last
    raise AssertionError("no such pair")


def colouring_controls(name):
    core = mt.Core(name)
    n, a, b, q, k = core.n, core.a, core.b, core.q, core.k
    t, size, lib = core.M.t, core.M.size, core.lib
    c = Controls(f"{name}.Checks", core.lib, f"Data {name}",
                 [f"{name}/{path.stem}" for path in sorted((here / name).glob("*.lean"))])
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
        i = min(x + 9, y - 1)
        new = data(rowT=[n * i + 3])
        changed(f"bit {i} 3 of the red rows changed: symmetry of the rows {x} to {y - 1}",
                f"Rows {new}.symmRow {x} {y}", new)
    num = core.nums
    step = next(d for d in range(lib.num) if not num[39] < num[40] ^ 1 << d < num[41])
    above, high = next((f, d) for f in range(n) for d in range(lib.pos) if core.pos[f] ^ 1 << d >= n)
    outside = next(d for d in range(lib.num) if core.typ[a + 2] ^ 1 << d not in core.sigma)
    if a:
        c.field("position 0 has the type of a constant blue vertex: typ_red", f"{data(typT=[0])}.Valid",
                "typ_red")
    for title, field, bits in (
            ("the number of vertex 5 is in sigma", "num_lt", dict(sigma=[num[5]])),
            (f"bit {step} of the number of vertex 40 changed", "num_step", dict(outT=[lib.num * 40 + step])),
            (f"core vertex {above} has a position above {n - 1}", "pos_lt", dict(posT=[lib.pos * above + high])),
            (f"bit {outside} of the type of position {a + 2} changed", "typ_copy",
             dict(typT=[lib.num * (a + 2) + outside])),
            (f"position {b + 3} has the type of a constant red vertex", "typ_blue",
             dict(typT=[lib.num * (b + 3)])),
            ("position 9 joined to itself", "row_irrefl", dict(rowT=[n * 9 + 9])),
            ("more constant red vertices than positions below b", "a_le", dict(a=b + 1)),
            ("b is larger than n", "b_le", dict(b=n + 1)),
            ("one more vertex of the Mathon graph", "num_step", dict(out=core.out + 1))):
        c.field(f"{title}: {field}", f"{data(**bits)}.Valid", field)
    new = data(posT=[lib.pos * 7])
    inverse = lambda x: f"∀ f < {x}.n, (order >>> ({lib.pos} * {x}.pos f)) &&& {(1 << lib.pos) - 1} = f"
    c.statement("core vertex 7 has the position of another one: pos_inv", inverse(new))
    c.statement("one more core vertex: pos_inv", inverse(data(n=n + 1)))

    # 2. the tables
    def tables(**bits):
        return c.define("Tables", "tables", **bits)

    for table, i, j, field in (("redT", 7, 8, "nb_row"), ("blueT", 50, 18, "nb_row"),
                               ("bitT", 90, 90, "bt_row")):
        c.field(f"bit {i} {j} of {table} changed: {field}",
                f"data.Neighbours {tables(**{table: [entry(n, i, j)]})}", field)
    for colour, table in ((1, "upRT"), (0, "upBT")):
        i = next((i for i in range(a, b) if core.up[colour][i]), None)
        if i is None:       # no items of this colour
            continue
        j = next(mt.bits(core.up[colour][i]))
        new = tables(**{table: [entry(n, i, j)]})
        x, y = next((x, y) for x, y in core.up_cuts if x <= i < y)
        changed(f"the item {i} {j} is not in {table}: rows {x} to {y - 1}",
                core.up_row(colour, x, y, tables=new), tables=new)

    # 3. the constant blue vertices, if they form a graph with a group of symmetries
    block = core.block
    if isinstance(block, mt.Orbits):
        h, m, z = block.h, block.m, block.n
        for title, field, bits in (("one difference inside orbit 0 changed", "conn_symm", dict(conn=[1])),
                                   ("one difference between the last two orbits changed", "conn_symm",
                                    dict(conn=[((m - 2) * m + m - 1) * z + 5])), ("n = 0", "n_pos", dict(n=0))):
            c.field(f"block: {title}: {field}", f"{c.define('Orbits', 'block', **bits)}.Checks", field)
        for i, hood in enumerate(block.hoods):
            new = c.define("Induced", f"orbit_{i}", hoodT=[lib.num * 3])
            c.field(f"orbit_{i}: vertex 3 changed: hood_spec", f"block.HoodChecks {i} {new}", "hood_spec")
            tables_of_induced(c, f"orbit_{i}", hood, lambda x, i=i: f"block.HoodChecks {i} {x}")
            search_of_induced(c, f"orbit_{i}", hood, block.t)
        c.field(f"orbit_{m - 1} for orbit 0: hood_spec", f"block.HoodChecks 0 orbit_{m - 1}", "hood_spec")
        for x, y in mt.in_parts(list(range(h)), mt.PAIRS):
            i, w = divmod(y - 1, z)         # the last row of this part is the element w of orbit i
            start = (i * m + i) * z
            d = next(d for d in range(1, w + 1) if not block.conn >> start + d & 1)
            new = c.define("Orbits", "block", conn=sorted({start + d, start + z - d}))
            changed(f"block: the difference {d} inside orbit {i} made blue: rows {x} to {y - 1}",
                    f"Rows (data.blockRow {new}.red) {x} {y}", new, old=f"Rows (data.blockRow block.red) {x} {y}")
    elif block:
        h = block.h
        d = next(d for d in range(1, h) if block.sub(0, d) != d)
        for title, field, bits in (("one difference changed", "conn_symm", dict(conn=[d])),
                                   ("b = 0", "b_pos", dict(b=0)), ("c = 0", "c_pos", dict(c=0))):
            c.field(f"block: {title}: {field}", f"{c.define('Cayley', 'block', **bits)}.Checks hood", field)
        new = c.define("Induced", "hood", hoodT=[lib.num * 3])
        c.field("hood: vertex 3 changed: hood_spec", f"block.Checks {new}", "hood_spec")
        tables_of_induced(c, "hood", block.hood, lambda x: f"block.Checks {x}")
        search_of_induced(c, "hood", block.hood, block.t)
        d = next(d for d in range(1, h) if not block.conn >> d & 1)
        new = c.define("Cayley", "block", conn=sorted({d, block.sub(0, d)}))
        for x, y in mt.in_parts(list(range(h)), mt.PAIRS):
            changed(f"block: the difference {d} made blue: rows {x} to {y - 1}",
                    f"Rows (data.blockRow {new}.red) {x} {y}", new, old=f"Rows (data.blockRow block.red) {x} {y}")

    # 4. the exceptional sets
    index = 0
    for colour, m in ((1, q), (0, k)):
        flag, first = str(bool(colour)).lower(), True
        for L, hood in core.sets[colour]:
            index += 1
            s, name_ = t + m - len(L), f"hood_{index}"
            checks = lambda x, L=list(L), s=s: f"data.ExactChecks {flag} {t + 1 + m} {L} {x} {s}"
            search_of_induced(c, name_, hood, s, checks)
            if not first:
                continue
            first = False
            tables_of_induced(c, name_, hood, checks)
            top = next((i, d) for i, x in enumerate(hood.hood) for d in range(lib.num)
                       if x ^ 1 << d >= size + n)
            new = c.define("Induced", name_, hoodT=[lib.num * top[0] + top[1]])
            c.field(f"{name_}: vertex {top[0]} has a number above {size + n - 1}: hood_lt", checks(new), "hood_lt")
            new = c.define("Induced", name_, hoodT=[lib.num * 3])
            c.field(f"{name_}: vertex 3 changed: hood_spec", checks(new), "hood_spec")
            c.field(f"{name_}: position {n} in the list: list_lt", checks(name_, [n, *L[1:]]), "list_lt")
            c.field(f"{name_}: one vertex more: size", checks(name_, s=s + 1), "size")

    # 5. smaller claims
    x, y = 0, core.side_cuts[-1][1]
    search = mt.Search(core.blue, core.red)
    side = ((1 << n) - 1) >> b << b
    w = next(w for w, ok in search.branch(k, side) if not ok)
    c.statement(f"the constant blue vertices contain no blue clique with {k} vertices",
                f"data.sidePiece tables {k - 1} {w} {w + 1} = true")
    for colour, m in ((1, q), (0, k)):
        word, flag = ("red", "true") if colour else ("blue", "false")
        less = core.recursion(colour)
        less.k = m - 1
        full = core.recursion(colour)
        for title, r, sets, claim, known in (
                (f"{word} cliques with at most {m - 1} vertices to delete", less, core.sets[colour], m - 1,
                 f"(exceptions {word}Sets)"),
                (f"{word} cliques without the exceptional sets", full, [], m, "(exceptions [])")):
            if claim < 0:
                continue
            masks = [sum(1 << i for i in L) for L, _ in sets]
            for x, y in core.item_cuts[colour]:
                for u in range(x, y):
                    r.row_cost(u)
                if any(all(W & mask != mask for mask in masks) for W in r.failing):
                    changed(f"{title}: rows {x} to {y - 1}",
                            f"Rows (data.itemsRow tables {flag} {claim} {known}) {x} {y}",
                            old=f"Rows (data.itemsRow tables {flag} {m} (exceptions {word}Sets)) {x} {y}")
                    break

    # 6. graphs with a clique that must not exist
    def recolour(i, j, colour):
        new = recoloured(core, i, j)
        sparse = lambda old, now: [entry(n, x, y) for x in range(n) for y in mt.bits(old[x] ^ now[x])]
        D = data(rowT=[n * i + j, n * j + i])
        T = tables(redT=sparse(core.red, new.red), blueT=sparse(core.blue, new.blue),
                   upRT=sparse(core.up[1], new.up[1]), upBT=sparse(core.up[0], new.up[0]))
        # the changed tables belong to the changed graph
        x, y = next((x, y) for x, y in core.pair_cuts if x <= max(i, j) < y)
        c.true += [f"Rows {D}.symmRow {x} {y}",
                   f"∀ i < {D}.n, {D}.nb {T} {str(bool(colour)).lower()} (code {T}.p i) >>> 52 = "
                   + (f"{D}.row i" if colour else f"{D}.row i ^^^ (2 ^ {D}.n - 1) ^^^ 2 ^ i")]
        x, y = next(((x, y) for x, y in core.up_cuts if x <= min(i, j) < y), core.up_cuts[0])
        c.true += [core.up_row(item, x, y, D, T) for item in (1, 0)]
        return new, D, T, f"positions {i} and {j} made {'red' if colour else 'blue'}"

    everything = (1 << n) - 1
    pairs = lambda I, J: ((i, j) for i in I for j in J if i != j)
    # red cliques with constant blue vertices
    for what, rows, I, title_ in (
            ("red", core.red_rows, range(b), "a constant blue vertex and another one"),
            ("inner", core.inner_rows, range(b, n), "constant blue vertices only")):
        if rows is None:
            continue
        i, j = new_clique(core.red, pairs(I, range(b, n)), everything if what == "red" else
                          everything >> b << b, t + 2 + q)
        new, D, T, title = recolour(i, j, 1)
        part = failing_part(rows, new.red, new.blue, t + q)
        text = list(rows.parts(f"{D}.redRow {T} {q}"))[part][0]
        changed(f"{title}, a red K_{t + 2 + q} with {title_}: {what} part {part + 1}", text, D, T)
    if block:
        # with the symmetries, the pairs with the first vertex of each orbit are enough
        first = range(b, n, block.n) if isinstance(block, mt.Orbits) else [b]
        pair = new_clique(core.red, pairs(first, range(b, n)), everything >> b << b, t + 2 + q)
        i, j = pair or next((b, j) for j in range(b + 1, n) if not core.red[b] >> j & 1)
        new, D, T, title = recolour(i, j, 1)
        x, y = next((x, y) for x, y in mt.in_parts(list(range(block.h)), mt.PAIRS) if x <= max(i, j) - b < y)
        what = f"a red K_{t + 2 + q} with constant blue vertices only" if pair else "not an edge of the block"
        changed(f"{title}, {what}: rows {x} to {y - 1} of the block", f"Rows ({D}.blockRow block.red) {x} {y}", D)
    # a blue clique with a constant red vertex
    if a:
        i, j = new_clique(core.blue, pairs(range(a), range(n)), everything, t + 2 + k)
        new, D, T, title = recolour(i, j, 0)
        part = failing_part(core.blue_rows, new.blue, new.red, t + k)
        text = list(core.blue_rows.parts(f"{D}.blueRow {T} {k}"))[part][0]
        changed(f"{title}, a blue K_{t + 2 + k} with a constant red vertex: part {part + 1}", text, D, T)
    # cliques with vertices outside the core
    for colour, m, others in ((1, q, range(b, n)), (0, k, range(a))):
        word, flag = ("red", "true") if colour else ("blue", "false")
        i, j, x, y = outside_clique(core, colour, m, others)
        new, D, T, title = recolour(i, j, colour)
        changed(f"{title}, a {word} K_{t + 2 + m} without constant vertices of the other colour: "
                f"rows {x} to {y - 1}",
                f"Rows ({D}.itemsRow {T} {flag} {m} (exceptions {word}Sets)) {x} {y}", D, T)

    # 7. the final theorems
    r, s, _ = cells.CELLS[name]
    v = cells.size(name)
    bound, graph, ramsey = (f"{name}.{x}" for x in mt.theorems(v))
    free = lambda v, r, s: f"∃ G : SimpleGraph (Fin {v}), G.CliqueFree {r} ∧ Gᶜ.CliqueFree {s}"
    drawn = lambda v, r, s: (f"∃ G : SimpleGraph (Fin {v}), (∀ i j, G.Adj i j ↔ {name}.data.red i j = true) ∧ "
                             f"G.CliqueFree {r} ∧ Gᶜ.CliqueFree {s}")
    number = lambda v, r, s: f"{v + 1} ≤ RamseyIncrement.ramseyNumber {r} {s}"
    final = c.misfits(f"{name}.Main", [
        (f"{proof}: {what}", statement(*args), proof)
        for proof, statement in ((bound, free), (graph, drawn), (ramsey, number))
        for what, args in ((f"{v + 1} vertices", (v + 1, r, s)), (f"red cliques below {r - 1}", (v, r - 1, s)),
                           (f"blue cliques below {s - 1}", (v, r, s - 1)))])
    return c.run() and final


if __name__ == "__main__":
    names = sys.argv[1:]
    if not names or not set(names) <= {"paley", *cells.CELLS}:
        sys.exit(__doc__)
    done = True
    for name in names:
        done = (paley_controls() if name == "paley" else colouring_controls(name)) and done
    print("ALL CONTROLS AS EXPECTED" if done else "SOME CONTROL IS WRONG")
    sys.exit(not done)
