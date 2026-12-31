"""Write the generated modules of one colouring, or of the Paley graph.

    python3 tools/make_tables.py NAME GRAPH LABELS K   write Tables, Valid, Exact, Block and Checks
                                                       in the folder NAME
    python3 tools/make_tables.py paley                 write RamseyBlocks/PaleySearch.lean
    ... --check                                        only compare the files with what would be written

GRAPH has one line of 0 and 1 per vertex, 1 = red.  The first vertices are vertices of M(797) in
increasing order, where M(797) is numbered A_x = x, B_x = 797 + x, a = 1594 and b = 1595; the lines
`old number` of LABELS give their numbers.  The other vertices are the core.  The script finds their
types from the graph and compares them with the other lines of LABELS: `copy number`, `allred` or
`allblue`.  The colouring has no red clique with 12 vertices and no blue clique with 11 + K vertices.

The proof does not depend on this script: the kernel checks every table against its definition, and
Export.lean prints the graph of the theorem.  The tags (the lowest 52 bits of the entries of the
tables for the searches) are arbitrary; they come from a fixed seed.  The numbers of the parts and the
exceptional sets come from a simulation of the searches; a wrong choice could only make the proof
fail or need more memory.
"""
import argparse
import hashlib
import random
import sys
import textwrap
from collections import Counter
from itertools import combinations
from pathlib import Path

P, TAG = 797, 52
SQ = {x * x % P for x in range(1, P)}
ONES = (1 << TAG) - 1
CAP = 60000          # the largest number of steps in one part of a search
PAIRS = 18000        # the largest number of pairs in one part of a check of all pairs
SMALL = 5            # the size of the exceptional sets
RED_CONST, BLUE_CONST = 2 * P + 2, 2 * P + 3


def red_m(u, v):
    """Red edges of M(797)."""
    u, v = min(u, v), max(u, v)
    if u == v:
        return False
    if v < 2 * P:
        d = (u - v) % P
        return d in SQ if (u < P) == (v < P) else d != 0 and d not in SQ
    return u < 2 * P and (v == 1594) == (u < P)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


# ---------------------------------------------------------------- the searches, with their steps

class Search:
    """The searches of Search.lean; `steps` counts the vertices handled by `colour`."""

    def __init__(self, row, non):
        self.row, self.non, self.steps, self.largest = row, non, 0, 0

    def left(self, c, U):
        for _ in range(c):
            if not U:
                break
            Q = U
            while Q:
                self.steps += 1
                b = Q & -Q
                U ^= b
                Q = (Q ^ b) & self.non[b.bit_length() - 1]
        return U

    def no_clique(self, t, X):
        if t == 0:
            return False
        return all(ok for _, ok in self.branch(t, X))

    def branch(self, t, X):
        """The vertices to branch on in `no_clique t X`, and the result for each."""
        B = self.left(t - 1, X)
        while B:
            b = B & -B
            i = b.bit_length() - 1
            X &= ~b
            B ^= b
            yield i, self.no_clique(t - 1, X & self.row[i])

    def pieces(self, t, X, n):
        """Cut `no_clique t X` into parts [x, y) with at most CAP steps."""
        cuts, x, start, before, inside = [], 0, self.steps, self.steps, 0
        for i, ok in self.branch(t, X):
            assert ok, "a clique"
            if inside and self.steps - start > CAP:
                cuts.append((x, i))
                x, start, inside = i, before, 0
            before, inside = self.steps, inside + 1
            self.largest = max(self.largest, self.steps - start)
        return cuts + [(x, n)]


def in_parts(costs, cap, first=0):
    """Cut the rows first, first + 1, ... into ranges with at most `cap` steps."""
    cuts, x, total = [], first, 0
    for i, c in enumerate(costs, first):
        if total and total + c > cap:
            cuts.append((x, i))
            x, total = i, 0
        total += c
    return cuts + [(x, first + len(costs))]


def decided(name, statement):
    """A theorem that the kernel decides."""
    line = f"theorem {name} : {statement} := by decide +kernel"
    if len(line) > 100:
        line = f"theorem {name} :\n    {statement} := by decide +kernel"
    return f"\n{line}\n"


def row_theorems(name, test, cuts):
    """The theorems for ranges of rows, and the proof for all rows."""
    test = f"({test})" if " " in test else test
    text = "".join(decided(f"{name}_{j + 1}", f"Rows {test} {x} {y}")
                   for j, (x, y) in enumerate(cuts))
    return text, trans([f"{name}_{j + 1}" for j in range(len(cuts))])


def trans(parts):
    """`parts` joined by `trans`."""
    return wrap(" <| ".join([f"{part}.trans" for part in parts[:-1]] + parts[-1:]))


def wrap(text):
    """`text` in lines of at most 90 characters."""
    return "\n    ".join(textwrap.wrap(text, 90, break_long_words=False, break_on_hyphens=False))


class Rows:
    """The searches for the cliques with t + 2 vertices whose first vertex i is below `count`: there
    is no clique with t + 1 vertices among the neighbours of i above i.  `jobs` lists the parts,
    (i, x, y) for a range of rows in one part, and (i, [(x, y), ...]) for one row in several parts."""

    def __init__(self, row, non, t, count):
        n = len(row)
        self.n = n
        search = Search(row, non)
        self.jobs, x, total = [], 0, 0
        for i in range(count):
            before = search.steps
            cuts = search.pieces(t + 1, row[i] >> i + 1 << i + 1, n)
            cost = search.steps - before
            if i > x and (total + cost > CAP or len(cuts) > 1):
                self.jobs.append((x, i))
                x, total = i, 0
            total += cost
            if len(cuts) > 1:
                self.jobs.append((i, cuts))
                x, total = i + 1, 0
        if x < count:
            self.jobs.append((x, count))
        self.steps, self.largest = search.steps, search.largest
        self.count = sum(1 if isinstance(job, int) else len(job) for _, job in self.jobs)

    def parts(self, test):
        """The statements for the parts, with the rows [x, y) and the vertices [u, v) to branch on."""
        for i, job in self.jobs:
            if isinstance(job, int):
                yield f"Rows ({test} 0 {self.n}) {i} {job}", (i, job), (0, self.n)
            else:
                for u, v in job:
                    yield f"{test} {u} {v} {i} = true", (i, i + 1), (u, v)

    def lean(self, name, test, tables, t, lt):
        """The theorems for the parts, and the steps of the proof that all rows are done.  It uses
        `g`, the correctness of the tables; `tables` are p, row, non, bit, n and adj, and `lt` proves
        the bound for the rows."""
        text = "".join(decided(f"{name}_{k}", statement)
                       for k, (statement, _, _) in enumerate(self.parts(test), 1))
        parts, k = [], 0
        for _, job in self.jobs:
            if isinstance(job, int):
                k += 1
                parts.append(f"rows {name}_{k}")
                continue
            chain = "start"
            for _ in job:
                k += 1
                chain = f"step {name}_{k} <|\n      {chain}"
            parts.append(f"row <|\n      {chain}")
        p, row, non, bit, n, adj = tables
        proof = ""
        if any(isinstance(job, int) for _, job in self.jobs):
            proof += f"""
  have rows {{x y : ℕ}} := Done.of_rows g {lt} (t := {t}) (x := x) (y := y)"""
        if any(not isinstance(job, int) for _, job in self.jobs):
            proof += f"""
  have row {{i : ℕ}} := Done.of_below (i := i) (t := {t}) (p := {p})
    (row := {row}) (non := {non}) (bit := {bit})
    (n := {n}) (adj := {adj})
  have step {{i x y : ℕ}} := row_step g {lt} (t := {t}) (i := i) (x := x) (y := y)
  have start {{i : ℕ}} := below_zero (p := {p}) (non := {non})
    (bit := {bit}) (n := {n}) (adj := {adj}) {t}
    (above {p} ({row}) {n} i)"""
        proof += "".join(f"\n  have d{j + 1} := {part}" for j, part in enumerate(parts))
        return text, f"""{proof}
  exact {trans([f"d{j + 1}" for j in range(len(parts))])}"""


# ---------------------------------------------------------------- tables

def pack(entries, width):
    value = 0
    for i, e in entries:
        assert 0 <= e < 1 << width
        value |= e << (width * i)
    return hex(value)


def modulus(n):
    """The least prime p such that 2 ^ 52, ..., 2 ^ (n + 51) are distinct modulo p."""
    p = n + 1
    while any(p % q == 0 for q in range(2, p)) or len({pow(2, i, p) for i in range(n)}) < n:
        p += 1
    return p


def by_code(rows, n, p, tags):
    """Rows of n bits as entries of n + 52 bits, looked up by 2 ^ (i + 52) % p."""
    codes = [pow(2, i + TAG, p) for i in range(n)]
    assert len(set(codes)) == n
    return pack([(codes[i], rows[i] << TAG | tags[i]) for i in range(n)], n + TAG)


def random_tags(seed, n):
    rng = random.Random(seed)
    return [rng.getrandbits(TAG) for _ in range(n)]


HEAD = """/-
{first}
Generated by tools/make_tables.py; do not edit by hand.{note}
-/
module

{imports}

@[expose] public section
"""


def induced_tables(name, graph):
    """The tables of an `Induced`, for `Rows.lean`."""
    return [f"{name}.{x}" for x in ("p", "row", "non", "bit", "m")] + [f"{name}.adj {graph}"]


class Induced:
    """The subgraph on a set of numbers, ordered by the number of neighbours in the set.
    `joined x` is the bit set of the neighbours of x."""

    def __init__(self, numbers, joined, t):
        inside = sum(1 << x for x in numbers)
        self.hood = sorted(numbers, key=lambda x: (-(joined(x) & inside).bit_count(), x))
        self.m = m = len(self.hood)
        self.row = [sum(1 << j for j, y in enumerate(self.hood) if joined(x) >> y & 1)
                    for x in self.hood]
        self.non = [((1 << m) - 1) ^ self.row[i] ^ (1 << i) for i in range(m)]
        self.rows = Rows(self.row, self.non, t, m)

    def lean(self, seed):
        m, p = self.m, modulus(self.m)
        return f"""Induced where
  m := {m}
  hoodT := {pack(enumerate(self.hood), 11)}
  p := {p}
  rowT := {by_code(self.row, m, p, [ONES] * m)}
  nonT := {by_code(self.non, m, p, [ONES] * m)}
  bitT := {by_code([1 << i for i in range(m)], m, p, random_tags(seed, m))}
"""


# ---------------------------------------------------------------- the constant blue vertices

class Block:
    """A Cayley graph on Z_a x Z_b x Z_c, the element (x, y, z) being number (x b + y) c + z."""
    GROUPS = {127: (1, 1, 127), 224: (16, 2, 7)}

    def __init__(self, red):
        self.h = h = len(red)
        self.group = a, b, c = self.GROUPS[h]

        def sub(x, y):
            return (((x // c // b - y // c // b) % a * b + (x // c - y // c) % b) * c
                    + (x % c - y % c) % c)
        self.sub = sub
        self.conn = ((1 << h) - 1) ^ red[0]          # with 0, the difference of equal elements
        assert all((red[x] >> y & 1) != (self.conn >> sub(x, y) & 1)
                   for x in range(h) for y in range(h))
        self.hood = Induced(list(bits(red[0])), lambda x: red[x], 9)

    def lean(self, name, note):
        a, b, c = self.group
        group = (f"the cyclic group of order {self.h}" if a == b == 1 else
                 f"the product of cyclic groups of orders {a}, {b} and {c}")
        parts, done = self.hood.rows.lean("search", "hood.rowTest 9", induced_tables("hood", "block.red"),
                                          9, "Induced.row_lt")
        head = HEAD.format(first=f"The graph of the {self.h} constant blue vertices.", note=note,
                           imports="public import RamseyBlocks.Cayley")
        return head + f"""
/-!
# The constant blue vertices

They form a Cayley graph on {group}.
Its red neighbours of `0` are {self.hood.m} vertices, ordered by their number of red neighbours among each
other; the search shows that they contain no red clique with 11 vertices.  `bound`: the graph has no
red clique with 12 vertices.
-/

namespace {name}

open RamseyBlocks Search

/-- The graph. -/
def block : Cayley where
  a := {a}
  b := {b}
  c := {c}
  conn := {hex(self.conn)}

/-- The red neighbours of `0`, and the tables for the search. -/
def hood : {self.hood.lean(self.h)}
set_option Elab.async false

theorem block_ok : block.Checks hood where
  b_pos := by decide
  c_pos := by decide
  conn_symm := by decide +kernel
  hood_spec := by decide +kernel
  row_spec := by decide +kernel
  row_self := by decide +kernel
  non_row := by decide +kernel
  bit_row := by decide +kernel

/-! ## The search

Each part has at most {CAP} colouring steps, because a `decide +kernel` keeps its cache until it
ends. -/
{parts}
theorem searched : hood.RowsDone block.red 9 0 hood.m := by
  have g := block_ok.good Cayley.red_irrefl fun _ _ _ _ ↦ block_ok.red_comm _ _{done}

/-- **The constant blue vertices contain no red clique with 12 vertices.** -/
theorem bound : RedBound block.h block.red := block_ok.redBound searched

end {name}
"""


# ---------------------------------------------------------------- the recursion of Covers.lean

class Covers:
    """`itemRow` with its steps, and the sets W for which the bound fails."""

    def __init__(self, row, non, up, k, b, side):
        self.row, self.up, self.k, self.b, self.side = row, up, k, b, side
        self.search = Search(row, non)
        self.scans, self.nodes, self.failing = 0, 0, Counter()

    def steps(self):
        return self.search.steps + self.scans

    def first_item(self, W):
        for u in bits(W):
            self.scans += 1
            if self.up[u] & W:
                return u, next(bits(self.up[u] & W))
        return None

    def pick(self, d, W):
        """A set of at most d vertices that meets the items in W, or None."""
        item = self.first_item(W)
        if item is None:
            return 0
        for w in item if d else ():
            X = self.pick(d - 1, W ^ 1 << w)
            if X is not None:
                return X | 1 << w
        return None

    def node(self, U, W, Q, depth):
        if (U, W, Q, depth) in self.memo:            # the kernel keeps the results, too
            return
        self.memo.add((U, W, Q, depth))
        self.nodes += 1
        X = next((X for X in (self.pick(d, W) for d in range(self.k + 1)) if X is not None), None)
        if X is None or not self.search.no_clique(self.k + 1 - X.bit_count(), Q):
            self.failing[W] += 1
            return
        R = U & ~X
        for u in bits(R):
            self.scans += 1
            self.items(u, self.up[u] & R, U & (self.row[u] | 1 << u), W, Q, depth)

    def items(self, u, partners, U, W, Q, depth):
        for v in bits(partners):
            self.scans += 1
            self.node(U & (self.row[v] | 1 << v), W | 1 << u | 1 << v,
                      Q & self.row[u] & self.row[v], depth + 1)

    def row_cost(self, u):
        """The steps for the cliques whose first vertex in an item is u."""
        self.memo, before = set(), self.steps()
        above = ((1 << self.b) - 1) >> u << u
        self.items(u, self.up[u], above & (self.row[u] | 1 << u), 0, self.side, 0)
        return self.steps() - before

    def exceptions(self):
        """Small sets such that every failing set contains one of them."""
        left, sets = set(self.failing), []
        while left:
            count = Counter(c for W in left for c in combinations(
                bits(W), min(SMALL, W.bit_count())))
            best = min(count, key=lambda c: (-count[c], c))
            sets.append(best)
            mask = sum(1 << i for i in best)
            left = {W for W in left if W & mask != mask}
        return sets


# ---------------------------------------------------------------- the colouring

class Core:
    def __init__(self, graph, labels, k):
        raw = Path(graph).read_bytes()
        self.sha = hashlib.sha256(raw).hexdigest()
        self.k = k
        G = raw.decode("ascii").split("\n")
        assert G.pop() == ""
        N = len(G)
        assert all(len(r) == N and set(r) <= {"0", "1"} for r in G)
        assert all(G[i][i] == "0" for i in range(N)) and ["".join(c) for c in zip(*G)] == G
        lines = Path(labels).read_text(encoding="ascii").splitlines()
        self.nums = nums = [int(x.split()[1]) for x in lines if x.startswith("old ")]
        self.out, self.n = out, n = len(nums), len(lines) - len(nums)
        assert out + n == N and nums == sorted(set(nums)) and 0 <= nums[0] and nums[-1] < 2 * P + 2
        for i in range(out):
            assert all((G[i][j] == "1") == red_m(nums[i], nums[j]) for j in range(i))
        self.sigma = sigma = sorted(set(range(2 * P + 2)) - set(nums))
        rows = {"".join("01"[red_m(s, v)] for v in nums): s for s in sigma}
        rows["1" * out], rows["0" * out] = RED_CONST, BLUE_CONST
        assert len(rows) == len(sigma) + 2
        types_ = [rows[G[out + f][:out]] for f in range(n)]
        names = {RED_CONST: "allred", BLUE_CONST: "allblue"}
        assert [names.get(t, f"copy {t}") for t in types_] == lines[out:]
        red = [int(G[out + f][out:][::-1], 2) for f in range(n)]
        # the order of the positions: constant red, copies, constant blue
        full = (1 << n) - 1
        blue_degree = lambda f: (full ^ red[f]).bit_count()
        const_red = sorted((f for f in range(n) if types_[f] == RED_CONST), key=blue_degree)
        copies = sorted((f for f in range(n) if types_[f] < RED_CONST), key=lambda f: -blue_degree(f))
        self.order = order = const_red + copies + [f for f in range(n) if types_[f] == BLUE_CONST]
        self.a, self.b = len(const_red), len(const_red) + len(copies)
        self.pos = pos = [0] * n
        for i, f in enumerate(order):
            pos[f] = i
        self.typ = [types_[f] for f in order]
        self.red = [sum(1 << pos[g] for g in bits(red[f])) for f in order]
        self.blue = [full ^ self.red[i] ^ (1 << i) for i in range(n)]
        self.block = Block([r >> self.b for r in self.red[self.b:]])
        self.make_labels()
        self.derive()
        self.make_whole(G)
        self.make_parts()

    def item(self, c, i, j):
        """Items of colour c (1 = red)."""
        t, u = self.typ[i], self.typ[j]
        if i == j:
            return t == (RED_CONST if c else BLUE_CONST)
        if t >= RED_CONST or u >= RED_CONST or (self.red[i] >> j & 1) != c:
            return False
        return t == u or red_m(t, u) != c

    def make_labels(self):
        """The label of a vertex is the vertex of the block whose red neighbours in the block are the
        most similar ones; vertices with few red neighbours in the block have no label (511)."""
        b, h = self.b, self.block.h
        inside = [r >> b for r in self.red]
        self.lab = []
        for i in range(b):
            extra = [(inside[i] & ~inside[b + x]).bit_count() for x in range(h)]
            self.lab.append(extra.index(min(extra)) if inside[i].bit_count() * 4 > h else 511)
        self.lab += range(h)

    def derive(self):
        """The hits, and the items of both colours."""
        n, b, lab = self.n, self.b, self.lab
        block = [r >> b for r in self.red[b:]]

        def hit(i, j):
            if not self.red[i] >> j & 1:
                return False
            if lab[i] == 511 or lab[j] == 511:
                return j >= b
            return not block[lab[i]] >> lab[j] & 1
        self.hit = [sum(1 << j for j in range(i + 1, n) if hit(i, j)) for i in range(n)]
        self.up = {c: [sum(1 << j for j in range(i, b) if self.item(c, i, j)) if i < b else 0
                       for i in range(n)] for c in (0, 1)}

    def make_whole(self, G):
        """The neighbours in the graph, in the numbering of Exact.lean: numbers of M(797), and
        1596 + position for the core."""
        number = self.nums + [RED_CONST + i for i in self.pos]
        everything = sum(1 << x for x in number)
        order = sorted(range(len(G)), key=lambda x: number[x])
        width = number[order[-1]] + 1
        self.whole = {0: {}, 1: {}}
        for x, line in enumerate(G):
            digits = ["0"] * width
            for y in order:
                digits[width - 1 - number[y]] = line[y]
            row = int("".join(digits), 2)
            self.whole[1][number[x]] = row
            self.whole[0][number[x]] = everything ^ row ^ (1 << number[x])

    def recursion(self, c):
        """The recursion for the cliques of colour c (1 = red)."""
        if c:
            return Covers(self.red, self.blue, self.up[1], 1, self.b, 0)
        side = ((1 << self.n) - 1) >> self.b << self.b
        return Covers(self.blue, self.red, self.up[0], self.k, self.b, side)

    def make_parts(self):
        a, b, n, k = self.a, self.b, self.n, self.k
        search = Search(self.red, self.blue)
        costs = []
        for i in range(n):
            before, X = search.steps, self.red[i]
            for j in bits(self.hit[i]):
                X &= ~(1 << j)
                assert search.no_clique(10, X & self.red[j]), "a red clique"
            costs.append(search.steps - before)
        self.hit_steps, self.hit_cuts = search.steps, in_parts(costs, CAP)
        self.blue_rows = Rows(self.blue, self.red, 9 + k, a)
        side = ((1 << n) - 1) >> b << b
        self.side_cuts = Search(self.blue, self.red).pieces(k + 1, side, n)
        self.pair_cuts = in_parts(list(range(n)), PAIRS)
        self.covers, self.item_cuts, self.sets = {}, {}, {}
        for c, m in ((1, 1), (0, k)):
            self.covers[c] = covers = self.recursion(c)
            first = 0 if c else a
            self.item_cuts[c] = in_parts([covers.row_cost(u) for u in range(first, b)], CAP, first)
            self.sets[c] = []
            for L in covers.exceptions():
                joint = -1
                for w in L:
                    joint &= self.whole[c][RED_CONST + w]
                hood = Induced(list(bits(joint)), self.whole[c].get, 9 + m - len(L))
                self.sets[c].append((L, hood))

    # ------------------------------------------------------------ the text of the modules

    def files(self, name):
        note = f"\nSHA-256 of the graph file: {self.sha}"
        return {f"{name}/Tables.lean": self.tables(name, note), f"{name}/Valid.lean": self.valid(name),
                f"{name}/Exact.lean": self.exact(name), f"{name}/Block.lean": self.block.lean(name, note),
                f"{name}/Checks.lean": self.checks(name)}

    def report(self):
        for what, rows in (("block", self.block.hood.rows), ("blue", self.blue_rows)):
            print(f"{what}: {rows.steps} steps in {rows.count} parts, at most {rows.largest}")
        print(f"hits: {self.hit_steps} steps in {len(self.hit_cuts)} parts")
        for c in (1, 0):
            r = self.covers[c]
            print(f"items of colour {c}: {r.nodes} nodes, {r.search.steps} + {r.scans} steps in "
                  f"{len(self.item_cuts[c])} parts, {len(r.failing)} failing sets")
            for L, hood in self.sets[c]:
                print(f"    exception {L}: {hood.m} vertices, {hood.rows.steps} steps")
        print("graph file", self.sha)

    def tables(self, name, note):
        n, b, p, k = self.n, self.b, modulus(self.n), self.k
        core = lambda rows, tags: by_code(rows, n, p, tags)
        head = HEAD.format(first=f"The colouring of {self.out + n} vertices: its data.", note=note,
                           imports="public import RamseyBlocks.Core")
        return head + f"""
/-!
# The data

`data` defines the graph: {self.out} vertices of `M(797)` and {n} core vertices, of which {self.a} are
constant red, {b - self.a} are copies of {len(self.sigma)} vertices of `M(797)`, and {n - b} are constant blue.  `tables` is only
used by the searches.  `Valid.lean` checks both.
-/

namespace {name}

open RamseyBlocks

/-- The data of the graph. -/
def data : Data where
  out := {self.out}
  outT := {pack(enumerate(self.nums), 11)}
  sigma := {hex(sum(1 << s for s in self.sigma))}
  n := {n}
  a := {self.a}
  b := {b}
  posT := {pack(enumerate(self.pos), 9)}
  typT := {pack(enumerate(self.typ), 11)}
  rowT := {pack(enumerate(self.red), n)}

/-- The tables for the searches. -/
def tables : Tables where
  p := {p}
  redT := {core(self.red, [ONES] * n)}
  blueT := {core(self.blue, [ONES] * n)}
  bitT := {core([1 << i for i in range(n)], random_tags(k, n))}
  upRT := {core(self.up[1], random_tags(k + 1, n))}
  upBT := {core(self.up[0], random_tags(k + 2, n))}
  hitT := {core(self.hit, random_tags(k + 3, n))}
  labT := {pack(enumerate(self.lab), 9)}

end {name}
"""

    def valid(self, name):
        symm, symm_all = row_theorems("symm", "data.symmRow", self.pair_cuts)
        head = HEAD.format(first=f"The colouring of {self.out + self.n} vertices: its data are correct.",
                           note="", imports=f"public import {name}.Tables")
        return head + f"""
/-!
# The data are correct

Each statement is a finite computation that the kernel carries out.
-/

namespace {name}

open RamseyBlocks Search Data

/-- The core vertex with each position, 9 bits each. -/
def order : ℕ := {pack(enumerate(self.order), 9)}

set_option Elab.async false
{symm}
theorem valid : data.Valid where
  num_lt := by decide +kernel
  num_step := by decide +kernel
  pos_lt := by decide +kernel
  pos_inv := ⟨order, by decide +kernel⟩
  typ_red := by decide +kernel
  typ_copy := by decide +kernel
  typ_blue := by decide +kernel
  row_symm := {symm_all}
  row_irrefl := by decide +kernel
  a_le := by decide
  b_le := by decide

theorem neighbours : data.Neighbours tables where
  nb_row := by decide +kernel
  bt_row := by decide +kernel

theorem up_rows : ∀ c : Bool, ∀ i < data.b, ∀ j < data.b, i ≤ j →
    data.itemB c i j = true → mem (data.up tables c (code tables.p i)) j = true := by decide +kernel

end {name}
"""

    def exact(self, name):
        text, k = "", 0
        lists = {}
        for c, colour, m in ((1, "red", 1), (0, "blue", self.k)):
            flag, proof = str(bool(c)).lower(), []
            for L, hood in self.sets[c]:
                k += 1
                assert len(hood.rows.jobs) == 1 and hood.rows.count == 1, "too many steps"
                text += f"""
/-- The common {colour} neighbours of the positions {', '.join(map(str, L))}. -/
def hood_{k} : {hood.lean(1000 * self.k + k)}
theorem exact_{k} : data.ExactOn {flag} {10 + m} {list(L)} :=
  ExactChecks.exact (I := hood_{k}) (t := {9 + m - len(L)}) {{
    list_lt := by decide
    hood_lt := by decide +kernel
    hood_spec := by decide +kernel
    row_spec := by decide +kernel
    row_self := by decide +kernel
    non_row := by decide +kernel
    bit_row := by decide +kernel
    rows := by decide +kernel
    size := by decide }} valid
"""
                proof.append(f".cons exact_{k} <|")
            entries = ", ".join(str(list(L)) for L, _ in self.sets[c])
            lists[colour] = f"""
/-- The exceptional sets for {colour} cliques. -/
def {colour}Sets : List (List ℕ) :=
  {wrap(f"[{entries}]")}

theorem {colour}_sets : data.ExactSets {flag} {10 + m} {colour}Sets :=
  {wrap(" ".join(proof + [".nil"]))}
"""
        what = ("The projection bound is enough for all cliques of this graph, so the lists are empty."
                if k == 0 else f"""For {k} sets `L` of positions, a search shows that the bound holds for every clique of the graph that
contains `L`.  In the recursion for the other cliques, these sets are the exceptions.""")
        head = HEAD.format(first=f"The colouring of {self.out + self.n} vertices: exceptional sets.",
                           note="", imports=f"public import {name}.Valid\npublic import RamseyBlocks.Exact")
        return head + f"""
/-!
# Exceptional sets

{what}
-/

namespace {name}

open RamseyBlocks Search Data

set_option Elab.async false
{text}{lists['red']}{lists['blue']}
end {name}
"""

    def checks(self, name):
        n, a, b, k = self.n, self.a, self.b, self.k
        items = {}
        for c, colour, m in ((1, "red", 1), (0, "blue", k)):
            items[c] = row_theorems(f"{colour}_items", f"data.itemsRow tables {str(bool(c)).lower()} {m} "
                                    f"(exceptions {colour}Sets)", self.item_cuts[c])
        labs, lab_all = row_theorems("labs", "data.labRow tables block.h block.red", self.pair_cuts)
        hits, hit_all = row_theorems("hits", "data.hitRow tables", self.hit_cuts)
        side, chain = "", "below_zero _ _"
        for j, (x, y) in enumerate(self.side_cuts, 1):
            side += f"""
theorem side_{j} : data.sidePiece tables {k} {x} {y} = true := by decide +kernel
"""
            chain = f"side_step neighbours valid side_{j} <|\n    {chain}"
        if a:
            blues, done = self.blue_rows.lean(
                "blue", f"data.blueRow tables {k}", ["tables.p", "data.nb tables false", "data.nb tables true",
                                                     "data.bt tables", "data.n", "data.adj false"],
                9 + k, "(nb_lt false)")
            blue_row = f"""
theorem blue_rows : data.BlueDone tables {k} 0 data.a := by
  have g := neighbours.good valid false{done}
"""
        else:
            blues, blue_row = "", f"""
theorem blue_rows : data.BlueDone tables {k} 0 data.a :=
  fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
"""
        head = HEAD.format(first=f"The colouring of {self.out + n} vertices: the checks by the kernel.",
                           note="", imports=f"public import {name}.Exact\npublic import {name}.Block")
        return head + f"""
/-!
# The checks

Each statement is a finite computation that the kernel carries out.  Long searches are cut into
parts of at most {CAP} steps, because a `decide +kernel` keeps its cache until it ends.
-/

namespace {name}

open RamseyBlocks Search Data

set_option Elab.async false

/-! ## Cliques that have vertices outside the core -/
{items[1][0]}{items[0][0]}{side}
/-! ## Red cliques with a constant blue vertex -/
{labs}
theorem lab_lt : ∀ i < data.n, data.b ≤ i → tables.lab i < block.h := by decide +kernel
{hits}
/-! ## Blue cliques with a constant red vertex -/
{blues}{blue_row}
/-! ## All checks -/

theorem checks :
    data.Checks tables {k} block.h block.red (exceptions redSets) (exceptions blueSets) where
  toNeighbours := neighbours
  up_row := up_rows
  red_items := {items[1][1]}
  blue_items :=
    {items[0][1]}
  side_blue := {chain}
  lab_row := {lab_all}
  lab_lt := lab_lt
  hit_row := {hit_all}
  blue_row := blue_rows

end {name}
"""


# ---------------------------------------------------------------- the Paley graph

def paley():
    """The common neighbours of 0 and 1 in the Paley graph."""
    row = [sum(1 << y for y in range(P) if (x - y) % P in SQ) for x in range(P)]
    return Induced(list(bits(row[0] & row[1])), row.__getitem__, 6)


def paley_search(hood):
    """The text of PaleySearch.lean."""
    parts, done = hood.rows.lean("paley_part", "paleyHood.rowTest 6",
                                 induced_tables("paleyHood", "paleyB"), 6, "Induced.row_lt")
    head = HEAD.format(first="The search in the Paley graph `P₇₉₇`.", note="",
                       imports="public import RamseyBlocks.Induced")
    return head + f"""
/-!
# The common neighbours of `0` and `1` in the Paley graph `P₇₉₇`

They are {hood.m} vertices, and the search shows that they contain no clique with 8 vertices.  The long
search is cut into parts of at most {CAP} steps, because a `decide +kernel` keeps its cache until it
ends.
-/

namespace RamseyBlocks

open Search

/-- `d` is a nonzero square mod 797, by Euler's criterion. -/
def isSq (d : ℕ) : Bool := d != 0 && d ^ 398 % 797 == 1

/-- Adjacency in the Paley graph, for numbers below 797. -/
def paleyB (x y : ℕ) : Bool := x != y && isSq ((x + 797 - y) % 797)

/-- The common neighbours of `0` and `1`, and the tables for the search. -/
def paleyHood : {hood.lean(P)}
set_option Elab.async false

theorem paleyHood_ok : paleyHood.Checks paleyB where
  row_spec := by decide +kernel
  row_self := by decide +kernel
  non_row := by decide +kernel
  bit_row := by decide +kernel

theorem paleyHood_lt : ∀ i < paleyHood.m, paleyHood.hood i < 797 := by decide +kernel

/-- Every common neighbour of `0` and `1` is in the list. -/
theorem paleyHood_spec : ∀ w < 797, isSq w = true → isSq ((w + 796) % 797) = true →
    ∃ i < paleyHood.m, paleyHood.hood i = w := by decide +kernel
{parts}
theorem paleyHood_searched
    (g : Good paleyHood.p paleyHood.row paleyHood.non paleyHood.bit paleyHood.m
      (paleyHood.adj paleyB)) : paleyHood.RowsDone paleyB 6 0 paleyHood.m := by{done}

end RamseyBlocks
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("graph", nargs="?")
    ap.add_argument("labels", nargs="?")
    ap.add_argument("k", nargs="?", type=int)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    root = Path(__file__).resolve().parent.parent
    if args.name == "paley":
        hood = paley()
        files = {"RamseyBlocks/PaleySearch.lean": paley_search(hood)}
        print(f"{hood.rows.steps} steps in {hood.rows.count} parts, at most {hood.rows.largest}")
    else:
        core = Core(args.graph, args.labels, args.k)
        files = core.files(args.name)
        core.report()
    for name, text in files.items():
        path = root / name
        if not args.check:
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != text:
            sys.exit(f"{name} differs from the tables of this graph file")
        print(f"{name}: {'as generated' if args.check else 'written'}")


if __name__ == "__main__":
    main()
