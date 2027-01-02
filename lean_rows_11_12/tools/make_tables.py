"""Write the generated modules.

    python3 tools/make_tables.py NAME ...      a colouring of cells.py: Tables, Valid, Exact, Red1, Red2,
                                               ..., Checks and Main in the folder NAME, and if they are
                                               needed, Block, Inner1, ..., Blue1, ... and Items1, ...
    python3 tools/make_tables.py paley         RamseyBlocks/PaleySearch.lean: the search for the cliques of
                                               the Mathon graph M(797)
    python3 tools/make_tables.py lists         Audit.lean and Export.lean
    python3 tools/make_tables.py all           all of these
    ... --check                                only compare the files with what would be written

The graph file has one line of 0 and 1 per vertex, 1 = red.  The first vertices are vertices of a Mathon
graph M(p) in increasing order, where M(p) is numbered A_x = x, B_x = p + x, a = 2 p and b = 2 p + 1; the
lines `old number` of the file with the labels give their numbers.  The other vertices are the core.  The
script finds their types from the graph and compares them with the other lines of labels: `copy number`,
`allred` or `allblue`.  The cliques of M(p) have at most t + 1 vertices in both colours, and the colouring
has no red clique with r = t + 2 + q vertices and no blue clique with s = t + 2 + k vertices.

The proof does not depend on this script: the kernel checks every table against its definition, and
Export.lean prints the graph of the theorem.  The tags (the lowest 52 bits of the entries of the
tables for the searches) are arbitrary; they come from a fixed seed.  The numbers of the parts and the
exceptional sets come from a simulation of the searches; a wrong choice could only make the proof
fail or need more memory.

The script can also write modules for Mathon graphs of other primes.  They need a library MathonBlocks,
which is not in this package, because all its colourings start from M(797).
"""
import argparse
import hashlib
import random
import sys
import textwrap
from collections import Counter
from itertools import combinations
from pathlib import Path

import cells

TAG = 52
ONES = (1 << TAG) - 1
CAP = 60000          # the largest number of steps in one part of a search
MODULE = 3000000     # the largest number of steps in one module, if it has more than one row
PAIRS = 18000        # the largest number of pairs in one part of a check of all pairs
UP = 8000            # the same for the tables of items, where a pair needs more memory
ITEMS = 600000       # if the recursions have more steps than this, they get modules of their own, with at
                     # most CAP steps if there is more than one part: these steps need more memory
SMALL = 5            # the size of the exceptional sets


class Library:
    """A folder with the general part of the proof.  RamseyBlocks is for colourings made from the Mathon graph
    M(797); MathonBlocks is the same for M(p), where p is any prime with p = 1 (mod 4), and uses the searches of
    RamseyBlocks.  `num` and `pos` are the numbers of bits for the number of a vertex and for a position in the
    core."""

    def __init__(self, p):
        self.any_prime = p != 797
        self.name, self.search, self.num, self.pos = (
            ("MathonBlocks", "RamseyBlocks.Search", 12, 10) if self.any_prime else ("RamseyBlocks", "Search", 11, 9))

    def opened(self, names=""):
        """The command that opens the library and these namespaces."""
        return " ".join(["open", self.name] + [self.search if x == "Search" else x for x in names.split()])


class Mathon:
    """The Mathon graph M(p): A_x is number x, B_x is p + x, a is 2 p and b is 2 p + 1.  Its cliques have at
    most t + 1 vertices, where t is the number of vertices of the largest cliques of the Paley graph.
    The types of the constant vertices are 2 p + 2 (red) and 2 p + 3 (blue)."""

    def __init__(self, p, t):
        self.p, self.t, self.size, self.lib = p, t, 2 * p + 2, Library(p)
        self.squares = {x * x % p for x in range(1, p)}
        self.red_const, self.blue_const = 2 * p + 2, 2 * p + 3

    def red(self, u, v):
        """The red edges."""
        p, u, v = self.p, min(u, v), max(u, v)
        if u == v:
            return False
        if v < 2 * p:
            d = (u - v) % p
            return d in self.squares if (u < p) == (v < p) else d != 0 and d not in self.squares
        return u < 2 * p and (v == 2 * p) == (u < p)

    def paley(self):
        """The common neighbours of 0 and 1 in the Paley graph."""
        p = self.p
        row = [sum(1 << y for y in range(p) if (x - y) % p in self.squares) for x in range(p)]
        return Induced(list(bits(row[0] & row[1])), row.__getitem__, self.t - 3, self.lib)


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


def sources(name, part):
    """The paragraph on the origin of the construction, for the docstring of the module `part`."""
    text = cells.SOURCES.get(name, {}).get(part, "")
    return "\n" + textwrap.fill(text, 100, break_long_words=False, break_on_hyphens=False) + "\n" if text else ""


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
    """The searches for the cliques with t + 2 vertices whose first vertex i is at least `first` and
    below `count`: there is no clique with t + 1 vertices among the neighbours of i above i.  `jobs`
    lists the parts, (i, x, y) for a range of rows in one part, and (i, [(x, y), ...]) for one row in
    several parts, each with the number of steps."""

    def __init__(self, row, non, t, count, first=0):
        n = len(row)
        self.n, self.t = n, t
        search = Search(row, non)
        self.jobs, x, total = [], first, 0
        for i in range(first, count):
            before = search.steps
            cuts = search.pieces(t + 1, row[i] >> i + 1 << i + 1, n)
            cost = search.steps - before
            if i > x and (total + cost > CAP or len(cuts) > 1):
                self.jobs.append((x, i, total))
                x, total = i, 0
            total += cost
            if len(cuts) > 1:
                self.jobs.append((i, cuts, cost))
                x, total = i + 1, 0
        if x < count:
            self.jobs.append((x, count, total))
        self.steps, self.largest = search.steps, search.largest
        self.count = sum(1 if isinstance(job, int) else len(job) for _, job, _ in self.jobs)

    def groups(self):
        """The jobs for one module each."""
        group, total = [], 0
        for job in self.jobs:
            if group and total + job[2] > MODULE:
                yield group
                group, total = [], 0
            group.append(job)
            total += job[2]
        if group:
            yield group

    def parts(self, test, jobs=None):
        """The statements for the parts, with the rows [x, y) and the vertices [u, v) to branch on."""
        for i, job, _ in jobs or self.jobs:
            if isinstance(job, int):
                yield f"Rows ({test} 0 {self.n}) {i} {job}", (i, job), (0, self.n)
            else:
                for u, v in job:
                    yield f"{test} {u} {v} {i} = true", (i, i + 1), (u, v)

    def lean(self, name, test, tables, t, lt, jobs=None, number=1):
        """The theorems for the parts, and the steps of the proof that all rows are done.  It uses
        `g`, the correctness of the tables; `tables` are p, row, non, bit, n and adj, and `lt` proves
        the bound for the rows.  The first theorem has the number `number`."""
        jobs = jobs or self.jobs
        text = "".join(decided(f"{name}_{k}", statement)
                       for k, (statement, _, _) in enumerate(self.parts(test, jobs), number))
        parts, k = [], number - 1
        for _, job, _ in jobs:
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
        if any(isinstance(job, int) for _, job, _ in jobs):
            proof += f"""
  have rows {{x y : ℕ}} := Done.of_rows g {lt} (t := {t}) (x := x) (y := y)"""
        if any(not isinstance(job, int) for _, job, _ in jobs):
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

    def __init__(self, numbers, joined, t, lib):
        self.lib = lib
        inside = sum(1 << x for x in numbers)
        self.hood = sorted(numbers, key=lambda x: (-(joined(x) & inside).bit_count(), x))
        self.m = m = len(self.hood)
        self.row = [sum(1 << j for j, y in enumerate(self.hood) if joined(x) >> y & 1)
                    for x in self.hood]
        self.non = [((1 << m) - 1) ^ self.row[i] ^ (1 << i) for i in range(m)]
        self.rows = Rows(self.row, self.non, t, m)

    def row_spec(self, name, graph, cap=PAIRS):
        """The proof that the table of neighbours is correct, and theorems for its parts, if it has more
        than `cap` pairs."""
        cuts = in_parts(list(range(self.m)), cap)
        if self.lib.any_prime and cuts[1:]:
            return row_theorems(f"{name}_row", f"{name}.rowSpec {graph}", cuts)
        return "", "by decide +kernel"

    def lean(self, seed):
        m, p = self.m, modulus(self.m)
        return f"""Induced where
  m := {m}
  hoodT := {pack(enumerate(self.hood), self.lib.num)}
  p := {p}
  rowT := {by_code(self.row, m, p, [ONES] * m)}
  nonT := {by_code(self.non, m, p, [ONES] * m)}
  bitT := {by_code([1 << i for i in range(m)], m, p, random_tags(seed, m))}
"""


# ---------------------------------------------------------------- the constant blue vertices

class Block:
    """A Cayley graph on Z_a x Z_b x Z_c, the element (x, y, z) being number (x b + y) c + z.  Red
    cliques have at most `bound` vertices."""

    def __init__(self, red, group, bound, lib):
        self.h, self.group, self.t, self.lib = len(red), group, bound - 2, lib
        self.conn = ((1 << self.h) - 1) ^ red[0]     # with 0, the difference of equal elements
        self.hood = Induced(list(bits(red[0])), lambda x: red[x], self.t, lib)
        self.searches = [self.hood.rows]
        self.about = "which form a Cayley graph"

    def sub(self, x, y):
        a, b, c = self.group
        return (((x // c // b - y // c // b) % a * b + (x // c - y // c) % b) * c
                + (x % c - y % c) % c)

    @classmethod
    def find(cls, red, bound, lib):
        """The graph as a Cayley graph, or None."""
        h = len(red)
        for a in range(1, h + 1):
            for b in range(1, h // a + 1):
                if h % (a * b):
                    continue
                self = cls.__new__(cls)
                self.group = a, b, h // (a * b)
                if all((red[x] >> y ^ red[0] >> self.sub(x, y)) & 1 == 0
                       for x in range(h) for y in range(h)):
                    return cls(red, self.group, bound, lib)
        return None

    def lean(self, name, note):
        a, b, c = self.group
        group = (f"the cyclic group of order {self.h}" if a == b == 1 else
                 f"the product of cyclic groups of orders {a}, {b} and {c}")
        t = self.t
        parts, done = self.hood.rows.lean("search", f"hood.rowTest {t}",
                                          induced_tables("hood", "block.red"), t, "Induced.row_lt")
        head = HEAD.format(first=f"The graph of the {self.h} constant blue vertices.", note=note,
                           imports=f"public import {self.lib.name}.Cayley")
        rows, row_spec = self.hood.row_spec("hood", "block.red")
        return head + f"""
/-!
# The constant blue vertices

They form a Cayley graph on {group}.
Its red neighbours of `0` are {self.hood.m} vertices, ordered by their number of red neighbours among each
other; the search shows that they contain no red clique with {t + 2} vertices.  `bound`: the graph has no
red clique with {t + 3} vertices.
-/

namespace {name}

{self.lib.opened("Search")}

/-- The graph. -/
def block : Cayley where
  a := {a}
  b := {b}
  c := {c}
  conn := {hex(self.conn)}

/-- The red neighbours of `0`, and the tables for the search. -/
def hood : {self.hood.lean(self.h)}
set_option Elab.async false
{rows}
theorem block_ok : block.Checks hood where
  b_pos := by decide
  c_pos := by decide
  conn_symm := by decide +kernel
  hood_spec := by decide +kernel
  row_spec := {row_spec}
  row_self := by decide +kernel
  non_row := by decide +kernel
  bit_row := by decide +kernel

/-! ## The search

Each part has at most {CAP} colouring steps, because a `decide +kernel` keeps its cache until it
ends. -/
{parts}
theorem searched : hood.RowsDone block.red {t} 0 hood.m := by
  have g := block_ok.good Cayley.red_irrefl fun _ _ _ _ ↦ block_ok.red_comm _ _{done}

/-- **Red cliques of the constant blue vertices have at most {t + 2} vertices.** -/
theorem bound : RedBound block.h block.red {t + 2} := block_ok.redBound searched

end {name}
"""


class Orbits:
    """A graph on `m` copies of the cyclic group of order n, which acts on it; the element x of copy i is
    number i n + x.  Red cliques have at most `bound` vertices."""

    def __init__(self, red, m, bound, lib):
        self.h, self.m, self.n, self.t, self.lib = len(red), m, len(red) // m, bound - 2, lib
        n, full = self.n, (1 << self.h) - 1
        assert m * n == self.h
        self.conn = sum((full ^ red[i * n]) << i * self.h for i in range(m))
        assert all((red[x] >> y & 1) == (x != y and not self.conn >> self.diff(x, y) & 1)
                   for x in range(self.h) for y in range(self.h)), "no symmetry"
        self.hoods = [Induced([x for x in bits(red[i * n]) if x >= i * n], lambda x: red[x], self.t, lib)
                      for i in range(m)]
        self.searches = [hood.rows for hood in self.hoods]
        self.about = f"on which the cyclic group of order {n} acts with {m} orbits"

    def diff(self, x, y):
        """The bit of `conn` for the vertices x and y."""
        n = self.n
        return (x // n * self.m + y // n) * n + (y - x) % n

    def lean(self, name, note):
        m, n, t = self.m, self.n, self.t
        text, searched = "", ".nil"
        for i, hood in enumerate(self.hoods):
            orbit = f"orbit_{i}"
            parts, done = hood.rows.lean(f"search_{i}", f"{orbit}.rowTest {t}",
                                         induced_tables(orbit, "block.red"), t, "Induced.row_lt")
            searched = f"(.cons {searched} {orbit}_ok {orbit}_searched)"
            rows, row_spec = hood.row_spec(orbit, "block.red")
            text += f"""
/-! ## The red neighbours of vertex `{i * n}`{f" from `{i * n}` on" if i else ""} -/

/-- These {hood.m} vertices, ordered by their number of red neighbours among each other, and the tables
for the search. -/
def {orbit} : {hood.lean(self.h + i)}{rows}
theorem {orbit}_ok : block.HoodChecks {i} {orbit} where
  hood_spec := by decide +kernel
  row_spec := {row_spec}
  row_self := by decide +kernel
  non_row := by decide +kernel
  bit_row := by decide +kernel
{parts}
theorem {orbit}_searched : {orbit}.RowsDone block.red {t} 0 {orbit}.m := by
  have g := {orbit}_ok.good Orbits.red_irrefl fun _ _ _ _ ↦ block_ok.red_comm _ _{done}
"""
        searched = f"block_ok.redBound {searched}"
        searched = searched if len(searched) <= 98 else wrap(searched)
        head = HEAD.format(first=f"The graph of the {self.h} constant blue vertices.", note=note,
                           imports=f"public import {self.lib.name}.Orbits")
        about = textwrap.fill(
            f"The cyclic group of order {n} acts on them with {m} orbits; vertex `{n} i + x` is the element `x` "
            f"of orbit `i`.  The searches show that the red neighbours of vertex `{n} i` with numbers from "
            f"`{n} i` on contain no red clique with {t + 2} vertices, for each `i`.  `bound`: the graph has no "
            f"red clique with {t + 3} vertices.", 100, break_on_hyphens=False)
        return head + f"""
/-!
# The constant blue vertices

{about}
{sources(name, "Block")}
Each part of a search has at most {CAP} colouring steps, because a `decide +kernel` keeps its cache
until it ends.
-/

namespace {name}

{self.lib.opened("Search")}

/-- The graph. -/
def block : Orbits where
  m := {m}
  n := {n}
  conn := {hex(self.conn)}

set_option Elab.async false

theorem block_ok : block.Checks where
  n_pos := by decide
  conn_symm := by decide +kernel
{text}
/-- **Red cliques of the constant blue vertices have at most {t + 2} vertices.** -/
theorem bound : RedBound block.h block.red {t + 2} :=
  {searched}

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
    def __init__(self, name):
        r, s, _ = cells.CELLS[name]
        graph, labels = cells.files(name)
        raw = graph.read_bytes()
        self.sha = hashlib.sha256(raw).hexdigest()
        self.M = M = Mathon(*cells.PRIMES[r])
        self.lib = M.lib
        self.q, self.k = q, k = r - M.t - 2, s - M.t - 2
        G = raw.decode("ascii").split("\n")
        assert G.pop() == ""
        N = len(G)
        assert all(len(r) == N and set(r) <= {"0", "1"} for r in G)
        assert all(G[i][i] == "0" for i in range(N)) and ["".join(c) for c in zip(*G)] == G
        lines = labels.read_text(encoding="ascii").splitlines()
        self.nums = nums = [int(x.split()[1]) for x in lines if x.startswith("old ")]
        self.out, self.n = out, n = len(nums), len(lines) - len(nums)
        assert out + n == N and nums == sorted(set(nums)) and 0 <= nums[0] and nums[-1] < M.size
        for i in range(out):
            assert all((G[i][j] == "1") == M.red(nums[i], nums[j]) for j in range(i))
        self.sigma = sigma = sorted(set(range(M.size)) - set(nums))
        rows = {"".join("01"[M.red(s, v)] for v in nums): s for s in sigma}
        rows["1" * out], rows["0" * out] = M.red_const, M.blue_const
        assert len(rows) == len(sigma) + 2
        types_ = [rows[G[out + f][:out]] for f in range(n)]
        names = {M.red_const: "allred", M.blue_const: "allblue"}
        assert [names.get(t, f"copy {t}") for t in types_] == lines[out:]
        red = [int(G[out + f][out:][::-1], 2) for f in range(n)]
        # the order of the positions: constant red, copies, constant blue
        full = (1 << n) - 1
        blue_degree = lambda f: (full ^ red[f]).bit_count()
        const_red = sorted((f for f in range(n) if types_[f] == M.red_const), key=blue_degree)
        const_red = [const_red[i] for i in cells.RED_ORDER.get(name, range(len(const_red)))]
        assert len(set(const_red)) == list(types_).count(M.red_const)
        copies = sorted((f for f in range(n) if types_[f] < M.red_const), key=lambda f: -blue_degree(f))
        self.order = order = const_red + copies + [f for f in range(n) if types_[f] == M.blue_const]
        self.a, self.b = len(const_red), len(const_red) + len(copies)
        self.pos = pos = [0] * n
        for i, f in enumerate(order):
            pos[f] = i
        self.typ = [types_[f] for f in order]
        self.red = [sum(1 << pos[g] for g in bits(red[f])) for f in order]
        self.blue = [full ^ self.red[i] ^ (1 << i) for i in range(n)]
        self.make_items()
        inside = [r >> self.b for r in self.red[self.b:]]
        self.block = (Orbits(inside, cells.ORBITS[name], M.t + 1 + q, M.lib) if name in cells.ORBITS else
                      Block.find(inside, M.t + 1 + q, M.lib))
        self.make_whole(G)
        self.make_parts()

    def item(self, c, i, j):
        """Items of colour c (1 = red)."""
        t, u = self.typ[i], self.typ[j]
        if i == j:
            return t == (self.M.red_const if c else self.M.blue_const)
        if t >= self.M.red_const or u >= self.M.red_const or (self.red[i] >> j & 1) != c:
            return False
        return t == u or self.M.red(t, u) != c

    def make_items(self):
        n, b = self.n, self.b
        self.up = {c: [sum(1 << j for j in range(i, b) if self.item(c, i, j)) if i < b else 0
                       for i in range(n)] for c in (0, 1)}

    def make_whole(self, G):
        """The neighbours in the graph, in the numbering of Exact.lean: numbers of M(p), and
        2 p + 2 + position for the core."""
        number = self.nums + [self.M.size + i for i in self.pos]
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
            return Covers(self.red, self.blue, self.up[1], self.q, self.b, 0)
        side = ((1 << self.n) - 1) >> self.b << self.b
        return Covers(self.blue, self.red, self.up[0], self.k, self.b, side)

    def make_parts(self):
        a, b, n, q, k, t = self.a, self.b, self.n, self.q, self.k, self.M.t
        self.red_rows = Rows(self.red, self.blue, t + q, b)
        self.inner_rows = None if self.block else Rows(self.red, self.blue, t + q, n, b)
        self.blue_rows = Rows(self.blue, self.red, t + k, a)
        side = ((1 << n) - 1) >> b << b
        self.side_cuts = Search(self.blue, self.red).pieces(k + 1, side, n)
        self.pair_cuts = in_parts(list(range(n)), PAIRS)
        self.up_cuts = in_parts([b - i for i in range(b)], UP)
        self.covers, self.item_costs, self.item_cuts, self.sets = {}, {}, {}, {}
        for c, m in ((1, q), (0, k)):
            self.covers[c] = covers = self.recursion(c)
            first = 0 if c else a
            self.item_costs[c] = {u: covers.row_cost(u) for u in range(first, b)}
            self.sets[c] = []
            for L in covers.exceptions():
                joint = -1
                for w in L:
                    joint &= self.whole[c][self.M.size + w]
                hood = Induced(list(bits(joint)), self.whole[c].get, t + m - len(L), self.lib)
                self.sets[c].append((L, hood))

        self.split = sum(sum(costs.values()) for costs in self.item_costs.values()) > ITEMS
        for c, costs in self.item_costs.items():
            self.item_cuts[c] = in_parts(list(costs.values()), CAP, min(costs, default=0))

    # ------------------------------------------------------------ the text of the modules

    def files(self, name):
        note = f"\nSHA-256 of the graph file: {self.sha}"
        files = {"Tables": self.tables(name, note), "Valid": self.valid(name), "Exact": self.exact(name)}
        if self.block:
            files["Block"] = self.block.lean(name, note)
        self.searches = {}
        for what, colour, rows in (("red", 1, self.red_rows), ("inner", 1, self.inner_rows),
                                   ("blue", 0, self.blue_rows)):
            texts = list(self.search_modules(name, what, colour, rows)) if rows and rows.jobs else []
            self.searches[what] = [f"{what.capitalize()}{j}" for j in range(1, len(texts) + 1)]
            files.update(zip(self.searches[what], texts))
        files.update(self.items_modules(name))
        files["Checks"] = self.checks(name)
        files["Main"] = self.main(name)
        out = {f"{name}/{module}.lean": text for module, text in files.items()}
        out[f"{name}.lean"] = "module\n\n" + "".join(
            f"public import {name}.{module}\n" for module in sorted(files))
        return out

    def report(self):
        for what, rows in (*(("block", rows) for rows in (self.block.searches if self.block else [])),
                           ("red", self.red_rows), ("inner", self.inner_rows), ("blue", self.blue_rows)):
            if rows:
                print(f"{what}: {rows.steps} steps in {rows.count} parts, at most {rows.largest}, "
                      f"{len(list(rows.groups()))} modules")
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
        prime = f"  p := {self.M.p}\n  t := {self.M.t}\n" * self.lib.any_prime
        head = HEAD.format(first=f"The colouring of {self.out + n} vertices: its data.", note=note,
                           imports=f"public import {self.lib.name}.Core")
        return head + f"""
/-!
# The data

`data` defines the graph: {self.out} vertices of `M({self.M.p})` and {n} core vertices, of which {self.a} are
constant red, {b - self.a} are copies of {len(self.sigma)} vertices of `M({self.M.p})`, and {n - b} are constant blue.  `tables` is only
used by the searches.  `Valid.lean` checks both.
-/

namespace {name}

{self.lib.opened()}

/-- The data of the graph. -/
def data : Data where
{prime}  out := {self.out}
  outT := {pack(enumerate(self.nums), self.lib.num)}
  sigma := {hex(sum(1 << s for s in self.sigma))}
  n := {n}
  a := {self.a}
  b := {b}
  posT := {pack(enumerate(self.pos), self.lib.pos)}
  typT := {pack(enumerate(self.typ), self.lib.num)}
  rowT := {pack(enumerate(self.red), n)}

/-- The tables for the searches. -/
def tables : Tables where
  p := {p}
  redT := {core(self.red, [ONES] * n)}
  blueT := {core(self.blue, [ONES] * n)}
  bitT := {core([1 << i for i in range(n)], random_tags(k, n))}
  upRT := {core(self.up[1], random_tags(k + 1, n))}
  upBT := {core(self.up[0], random_tags(k + 2, n))}

end {name}
"""

    def up_row(self, c, x, y, data="data", tables="tables"):
        """The table of the items of colour c has all items with first vertex in [x, y)."""
        flag = str(bool(c)).lower()
        return (f"∀ i < {y}, {x} ≤ i → ∀ j < {data}.b, i ≤ j → {data}.itemB {flag} i j = true → "
                f"mem ({data}.up {tables} {flag} (code {tables}.p i)) j = true")

    def up_rows(self):
        """The theorems for the parts of the tables of items, and the theorem for all of them."""
        text, cases = "", ""
        for c, colour in ((1, "red"), (0, "blue")):
            proof = ""
            for j, (x, y) in enumerate(self.up_cuts, 1):
                row = self.up_row(c, x, y).replace("→ mem", "→\n    mem")
                text += f"\ntheorem up_{colour}_{j} : {row} := by decide +kernel\n"
                low = "(Nat.zero_le i)" if j == 1 else f"(Nat.not_lt.1 h{j - 1})"
                proof += (f"\n      up_{colour}_{j} i hi {low}" if j == len(self.up_cuts) else
                          f"\n    if h{j} : i < {y} then up_{colour}_{j} i h{j} {low} else")
            cases += f"  | {str(bool(c)).lower()}, i, hi =>{proof}\n"
        return text + f"""
theorem up_rows : ∀ c : Bool, ∀ i < data.b, ∀ j < data.b, i ≤ j →
    data.itemB c i j = true → mem (data.up tables c (code tables.p i)) j = true
{cases}"""

    def valid(self, name):
        symm, symm_all = row_theorems("symm", "data.symmRow", self.pair_cuts)
        lib, p = self.lib, self.M.p
        paley = f"\npublic import {lib.name}.Paley{p}" * lib.any_prime
        mathon = f"\n  mathon := Paley{p}.mathon" * lib.any_prime
        head = HEAD.format(first=f"The colouring of {self.out + self.n} vertices: its data are correct.",
                           note="", imports=f"public import {name}.Tables{paley}")
        return head + f"""
/-!
# The data are correct

Each statement is a finite computation that the kernel carries out.
-/

namespace {name}

{self.lib.opened("Search Data")}

/-- The core vertex with each position, {self.lib.pos} bits each. -/
def order : ℕ := {pack(enumerate(self.order), self.lib.pos)}

set_option Elab.async false
{symm}
theorem valid : data.Valid where{mathon}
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
{self.up_rows()}
end {name}
"""

    def exact(self, name):
        text, k = "", 0
        lists = {}
        for c, colour, m in ((1, "red", self.q), (0, "blue", self.k)):
            flag, proof = str(bool(c)).lower(), []
            for L, hood in self.sets[c]:
                k += 1
                assert len(hood.rows.jobs) == 1 and hood.rows.count == 1, "too many steps"
                text += f"""
/-- The common {colour} neighbours of the positions {', '.join(map(str, L))}. -/
def hood_{k} : {hood.lean(1000 * self.k + k)}
theorem exact_{k} : data.ExactOn {flag} {self.M.t + 1 + m} {list(L)} :=
  ExactChecks.exact (I := hood_{k}) (t := {self.M.t + m - len(L)}) {{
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

theorem {colour}_sets : data.ExactSets {flag} {self.M.t + 1 + m} {colour}Sets :=
  {wrap(" ".join(proof + [".nil"]))}
"""
        what = ("The projection bound is enough for all cliques of this graph, so the lists are empty."
                if k == 0 else f"""For {k} sets `L` of positions, a search shows that the bound holds for every clique of the graph that
contains `L`.  In the recursion for the other cliques, these sets are the exceptions.""")
        head = HEAD.format(first=f"The colouring of {self.out + self.n} vertices: exceptional sets.",
                           note="", imports=f"public import {name}.Valid\npublic import {self.lib.name}.Exact")
        return head + f"""
/-!
# Exceptional sets

{what}
-/

namespace {name}

{self.lib.opened("Search Data")}

set_option Elab.async false
{text}{lists['red']}{lists['blue']}
end {name}
"""

    def search_modules(self, name, what, colour, rows):
        """The modules with the searches for the rows of one colour."""
        q, k, bound = self.q, self.k, self.M.t + 1
        t = self.M.t + (q if colour else k)
        flag, other = str(bool(colour)).lower(), str(not colour).lower()
        test, done, title, about = {
            "red": (f"data.redRow tables {q}", f"data.RedDone tables {q}", "red cliques",
                    "The red cliques of the core whose first vertex is not constant blue have at most "
                    f"{bound + q} vertices."),
            "inner": (f"data.redRow tables {q}", f"data.RedDone tables {q}",
                      "red cliques of constant blue vertices",
                      f"The red cliques of constant blue vertices have at most {bound + q} vertices."),
            "blue": (f"data.blueRow tables {k}", f"data.BlueDone tables {k}",
                     "blue cliques with a constant red vertex",
                     f"The blue cliques of the core with a constant red vertex have at most {bound + k} "
                     "vertices.")}[what]
        groups, number = list(rows.groups()), 1
        for j, jobs in enumerate(groups, 1):
            text, proof = rows.lean(what, test, [
                "tables.p", f"data.nb tables {flag}", f"data.nb tables {other}", "data.bt tables",
                "data.n", f"data.adj {flag}"], t, f"(nb_lt {flag})", jobs, number)
            first, last = jobs[0][0], jobs[-1][1] if isinstance(jobs[-1][1], int) else jobs[-1][0] + 1
            steps = sum(cost for _, _, cost in jobs)
            number += sum(1 if isinstance(job, int) else len(job) for _, job, _ in jobs)
            head = HEAD.format(first=f"The colouring of {self.out + self.n} vertices: {title}, "
                                     f"part {j} of {len(groups)}.",
                               note="", imports=f"public import {name}.Valid")
            yield head + f"""
/-!
# {title.capitalize()}

{textwrap.fill(f"{about}  This module has the cliques whose first vertex is one of the positions "
               f"{first} to {last - 1}: {steps} steps, cut into parts of at most {CAP}, because a "
               "`decide +kernel` keeps its cache until it ends.", 100, break_on_hyphens=False)}
-/

namespace {name}

{self.lib.opened("Search Data")}

set_option Elab.async false
{text}
theorem {what}_rows_{j} : {done} {first} {last} := by
  have g := neighbours.good valid {flag}{proof}

end {name}
"""

    def joined(self, what):
        """The proof that all rows are done, from the modules."""
        if not self.searches[what]:
            return "fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)"
        return trans([f"{what}_rows_{j}" for j in range(1, len(self.searches[what]) + 1)])

    def main(self, name):
        n, r, s, copies = self.out + self.n, self.M.t + 2 + self.q, self.M.t + 2 + self.k, self.b - self.a
        bound, graph, ramsey = theorems(n)
        exact, lib = any(self.sets.values()), self.lib.name
        digits = str(n).translate(str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉"))
        cayley = f", {self.block.about} (`Block.lean`)" if self.block else ""
        about = textwrap.fill(
            f"A red/blue colouring of `K{digits}` without a red clique of {r} vertices and without a blue "
            f"clique of {s}.  It consists of {self.out} vertices of the Mathon graph `M({self.M.p})` and a core of "
            f"{self.n} vertices: {f'{self.a} constant red vertices, ' * bool(self.a)}{copies} copies of "
            f"{len(self.sigma)} vertices of `M({self.M.p})`{',' * bool(self.a)} and {self.n - self.b} constant blue "
            f"vertices{cayley}.  See "
            f"`{lib}/Graph.lean` for the definition and `{lib}/Projection.lean`"
            + (f", `{lib}/Core.lean` and `{lib}/Exact.lean`" if exact else f" and `{lib}/Core.lean`")
            + " for the proof.  The other files of this folder have the data and the checks by the kernel.",
            100, break_on_hyphens=False)
        head = HEAD.format(first=f"R({r},{s}) ≥ {n + 1}.", note="", imports=f"public import {name}.Checks\n"
                           "public import RamseyIncrement.RamseyNumber")
        return head + f"""
/-!
# `R({r},{s}) ≥ {n + 1}`

{about}
{sources(name, "Main")}-/

namespace {name}

{self.lib.opened("Data")}

/-- **`R({r},{s}) ≥ {n + 1}`**, for the graph that `Export.lean` prints. -/
theorem {graph} : ∃ G : SimpleGraph (Fin {n}),
    (∀ i j, G.Adj i j ↔ data.red i j = true) ∧ G.CliqueFree {r} ∧ Gᶜ.CliqueFree {s} :=
  ⟨graph valid, fun _ _ ↦ Iff.rfl, checks.ramseyFree valid inner red_sets.exc blue_sets.exc⟩

/-- **`R({r},{s}) ≥ {n + 1}`** in Mathlib's terms: a graph on {n} vertices without a clique of {r}
vertices and without an independent set of {s} vertices. -/
theorem {bound} : ∃ G : SimpleGraph (Fin {n}), G.CliqueFree {r} ∧ Gᶜ.CliqueFree {s} :=
  let ⟨G, _, h⟩ := {graph}
  ⟨G, h⟩

/-- **`R({r},{s}) ≥ {n + 1}`.** -/
theorem {ramsey} : {n + 1} ≤ RamseyIncrement.ramseyNumber {r} {s} :=
  RamseyIncrement.ramseyNumber_lower_bound {bound}

end {name}
"""

    def items_modules(self, name):
        """The parts of the recursions: `items_text` for Checks.lean, or modules if there are too many
        steps.  `items_proof[c]` is the proof for all rows of colour c."""
        parts, self.items_text, self.items_proof, self.items_names = [], "", {}, []
        for c, colour, m in ((1, "red", self.q), (0, "blue", self.k)):
            test = f"(data.itemsRow tables {str(bool(c)).lower()} {m} (exceptions {colour}Sets))"
            cuts = self.item_cuts[c]
            for j, (x, y) in enumerate(cuts, 1):
                parts.append((sum(self.item_costs[c][u] for u in range(x, y)),
                              decided(f"{colour}_items_{j}", f"Rows {test} {x} {y}")))
            self.items_proof[c] = trans([f"{colour}_items_{j}" for j in range(1, len(cuts) + 1)])
        if not self.split:
            self.items_text = "".join(text for _, text in parts)
            return {}
        modules = {}
        for j, (x, y) in enumerate(in_parts([cost for cost, _ in parts], CAP), 1):
            self.items_names.append(f"Items{j}")
            head = HEAD.format(first=f"The colouring of {self.out + self.n} vertices: the recursion, part {j}.",
                               note="", imports=f"public import {name}.Exact")
            modules[f"Items{j}"] = head + f"""
/-!
# Cliques that have vertices outside the core

The recursion of `RamseyBlocks/Covers.lean`, for a range of first vertices in each theorem.
-/

namespace {name}

{self.lib.opened("Search Data")}

set_option Elab.async false
{"".join(text for _, text in parts[x:y])}
end {name}
"""
        return modules

    def checks(self, name):
        n, b, q, k = self.n, self.b, self.q, self.k
        if self.block:
            rows, rows_all = row_theorems("block_row", "data.blockRow block.red",
                                          in_parts(list(range(n - b)), PAIRS))
            inner = f"""
{rows.strip()}

theorem inner : data.RedInner {q} := bound.inner (by decide) <|
  {rows_all}
"""
        else:
            inner = f"""
theorem inner : data.RedInner {q} := checks.inner valid <|
  {self.joined("inner")}
"""
        side, chain = "", "below_zero _ _"
        for j, (x, y) in enumerate(self.side_cuts, 1):
            side += f"""
theorem side_{j} : data.sidePiece tables {k} {x} {y} = true := by decide +kernel
"""
            chain = f"side_step neighbours valid side_{j} <|\n    {chain}"
        head = HEAD.format(first=f"The colouring of {self.out + n} vertices: the checks by the kernel.",
                           note="", imports="\n".join(f"public import {name}.{module}" for module in (
                               ["Exact"] + ["Block"] * bool(self.block) + sum(self.searches.values(), []) + self.items_names)))
        return head + f"""
/-!
# The checks

Each statement is a finite computation that the kernel carries out.  The searches for the red
cliques with a constant blue vertex and for the blue cliques with a constant red vertex are in modules
of their own.
-/

namespace {name}

{self.lib.opened("Search Data")}

set_option Elab.async false

/-! ## Cliques that have vertices outside the core -/
{self.items_text}{side}
/-! ## All checks -/

theorem checks : data.Checks tables {q} {k} (exceptions redSets) (exceptions blueSets) where
  toNeighbours := neighbours
  up_row := up_rows
  red_items := {self.items_proof[1]}
  blue_items :=
    {self.items_proof[0]}
  side_blue := {chain}
  red_row := {self.joined("red")}
  blue_row := {self.joined("blue")}

/-! ## Red cliques of constant blue vertices -/
{inner}
end {name}
"""


# ---------------------------------------------------------------- the Paley graph

def theorems(n):
    """The names of the main theorems, for a colouring with n vertices."""
    return f"lower_bound_{n + 1}", f"graph_{n}", "ramsey_lower_bound"


def paley_search_797(hood):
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
def paleyHood : {hood.lean(797)}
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


def paley_search(M, hood):
    """The text of Paley{p}.lean, for a prime p other than 797."""
    p, t = M.p, hood.rows.t
    parts, done = hood.rows.lean("part", f"hood.rowTest {t}", induced_tables("hood", f"(paleyB {p})"), t,
                                 "Induced.row_lt")
    rows, row_spec = hood.row_spec("hood", f"(paleyB {p})", PAIRS // 2)
    place = {x: i + 1 for i, x in enumerate(hood.hood)}
    spec, hood_spec = row_theorems("hood_listed", f"hood.listed {p}",
                                   in_parts([place.get(w, 1) for w in range(p)], PAIRS))
    head = HEAD.format(first=f"The cliques of the Mathon graph `M({p})`.", note="",
                       imports="public import MathonBlocks.Mathon\npublic import Mathlib.Tactic.NormNum.Prime")
    about = textwrap.fill(
        f"In the Paley graph `P_{p}`, the common neighbours of `0` and `1` are {hood.m} vertices, and the search "
        f"shows that they contain no clique with {t + 2} vertices.  So the cliques of `P_{p}` have at most {M.t} "
        f"vertices, and those of `M({p})` at most {M.t + 1}, in both colours (`mathon`).", 100, break_on_hyphens=False)
    return head + f"""
/-!
# The cliques of `M({p})`

{about}

The long search is cut into parts of at most {CAP} steps, because a `decide +kernel` keeps its cache
until it ends.
-/

namespace MathonBlocks.Paley{p}

open RamseyBlocks.Search

instance prime : PaleyPrime {p} := ⟨by norm_num, by norm_num⟩

/-- The common neighbours of `0` and `1`, and the tables for the search. -/
def hood : {hood.lean(p)}
set_option Elab.async false
{spec}{rows}
theorem hood_ok : PaleyChecks {p} hood where
  hood_lt := by decide +kernel
  hood_spec := {hood_spec}
  row_spec := {row_spec}
  row_self := by decide +kernel
  non_row := by decide +kernel
  bit_row := by decide +kernel
{parts}
theorem searched : hood.RowsDone (paleyB {p}) {t} 0 hood.m := by
  have g := hood_ok.good (paleyB_irrefl {p}) hood_ok.symm{done}

/-- **The cliques of `M({p})` have at most {M.t + 1} vertices, in both colours.** -/
theorem mathon : MathonBound {p} {M.t + 1} := hood_ok.mathonBound searched

end MathonBlocks.Paley{p}
"""


# ---------------------------------------------------------------- the lists of theorems

def audit():
    """The text of Audit.lean."""
    names = [f"{name}.{x}" for name in cells.CELLS for x in theorems(cells.size(name))]
    checks = "\n".join(f"#check {x}" for x in names)
    axioms = "\n".join(f"#print axioms {x}" for x in names)
    text = "\n".join(f"import {name}.Main" for name in cells.CELLS) + f"""

/-! Prints the main theorems and the axioms they use, and restates the results in the terms of
Mathlib.  Generated by tools/make_tables.py; do not edit by hand. -/

{checks}

{axioms}
"""
    for name, (r, s, _) in cells.CELLS.items():
        n = cells.size(name)
        text += f"""
example : ∃ G : SimpleGraph (Fin {n}), G.CliqueFree {r} ∧ Gᶜ.CliqueFree {s} :=
  {name}.{theorems(n)[0]}
"""
    return text


def export():
    """The text of Export.lean."""
    names = list(cells.CELLS)
    text = "\n".join(f"import {name}.Main" for name in names) + f"""

/-! Prints the graph of a proof, one line per vertex; character j of line i is 1 if i and j are
    adjacent (red) and 0 if they are not.
    usage: lake env lean --run Export.lean NAME
    NAME: {', '.join(names)}
    Generated by tools/make_tables.py; do not edit by hand. -/

-- What is printed is the adjacency relation of the graphs in the theorems.
"""
    for name, (r, s, _) in cells.CELLS.items():
        n = cells.size(name)
        text += f"""example : ∃ G : SimpleGraph (Fin {n}), (∀ i j, G.Adj i j ↔ {name}.data.red i j = true) ∧
    G.CliqueFree {r} ∧ Gᶜ.CliqueFree {s} := {name}.{theorems(n)[1]}

"""
    cases = "\n".join(f'    | ["{name}"] => pure ({cells.size(name)}, {name}.data.red)' for name in names)
    return text + f"""def main (args : List String) : IO Unit := do
  let (n, red) ← match args with
{cases}
    | _ => throw (.userError "usage: lake env lean --run Export.lean NAME, for example {names[0]}")
  for i in [:n] do
    let mut s := ""
    for j in [:n] do s := s.push (if red i j then '1' else '0')
    IO.println s
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("names", nargs="+", choices=["all", "paley", "lists", *cells.CELLS])
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    names = ["paley", *cells.CELLS, "lists"] if "all" in args.names else args.names
    for name in names:
        if name == "paley":
            files = {}
            for p, t in sorted(set(cells.PRIMES.values())):
                M = Mathon(p, t)
                hood = M.paley()
                files |= ({f"MathonBlocks/Paley{p}.lean": paley_search(M, hood)} if M.lib.any_prime else
                          {"RamseyBlocks/PaleySearch.lean": paley_search_797(hood)})
                print(f"P_{p}: {hood.m} vertices, {hood.rows.steps} steps in {hood.rows.count} parts, at most "
                      f"{hood.rows.largest}")
        elif name == "lists":
            files = {"Audit.lean": audit(), "Export.lean": export()}
        else:
            core = Core(name)
            files = core.files(name)
            print(f"{name}: {core.out + core.n} vertices, {core.out} + {core.n} = {core.out} + {core.a} + "
                  f"{core.b - core.a} + {core.n - core.b}")
            core.report()
            # modules that an earlier colouring needed
            for path in sorted((cells.ROOT / name).glob("*.lean")):
                if f"{name}/{path.name}" not in files:
                    if args.check:
                        sys.exit(f"{name}/{path.name} does not belong to this graph file")
                    path.unlink()
        for file, text in files.items():
            path = cells.ROOT / file
            if not args.check:
                path.parent.mkdir(exist_ok=True)
                path.write_text(text, encoding="utf-8")
            elif path.read_text(encoding="utf-8") != text:
                sys.exit(f"{file} differs from the tables of this graph file")
        print(f"{name}: {len(files)} files {'as generated' if args.check else 'written'}", flush=True)


if __name__ == "__main__":
    main()
