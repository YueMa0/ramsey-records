#!/usr/bin/env python3
"""Check that graphs/r12_13_1706.txt has no red K_12 and no blue K_13, so R(12,13) >= 1707.  Standard library only.

usage: python3 check/check_1706.py [graphs/r12_13_1706.txt graphs/r12_13_1706_labels.txt]

M = M(797) is the Mathon-Shearer colouring of K_1596.  Its vertices are the pairs (x, s) with x in F_797 or x = oo, and s = 1 or -1.
For x != y the edge from (x, s) to (y, t) is red if s*t*C(x, y) = 1 and blue otherwise; C(x, y) is the quadratic character of
x - y, and C(oo, x) = C(x, oo) = 1.  The edge from (x, 1) to (x, -1) is blue.  Vertex number x is (x, 1), 797 + x is (x, -1),
1594 is (oo, 1) and 1595 is (oo, -1).

Line i of the label file describes vertex i of the colouring (both start from 0):
  old x      the vertex x of M;
  copy x     a new vertex with the same colours as x towards all old vertices (x itself is not in the colouring);
  allred     a new vertex joined in red to all old vertices;
  allblue    a new vertex joined in blue to all old vertices.
The script checks every one of these statements against the graph file.  Edges between two new vertices are free, and are read from
the file.  Then it shows:

 1. M has no monochromatic K_11.  Four permutations of the vertices are checked to keep all colours.  By means of them every
    red (or blue) clique with at least 3 vertices can be moved so that it contains three given vertices.  An exhaustive search
    among their 198 common neighbours finds at most 7 more.
 2. No red K_12.  Let K be a red clique and S the set of its new vertices.
    If S has an allblue vertex, then K has no old vertex and K = S.  The largest red clique of new vertices is computed.
    Otherwise let D be the set of the x for which S has a copy of x, and w(D) the size of the largest red clique of M in D.
    The old vertices of K form a red clique of M, and all of them are joined in red to all of D.  Together with a red clique in D
    they are a red clique of M, so there are at most 10 - w(D) of them, and |K| <= 10 + |S| - w(D).
    If a vertex is added to S, then |S| grows by 1 and w(D) by at most 1.  So it is enough to look at the maximal red cliques S
    of new vertices that are not allblue.  They are all listed.
 3. No blue K_13, in the same way with the colours exchanged.
"""
import sys
from operator import itemgetter

Q, INF = 797, 797
N_M = 2 * (Q + 1)
LIMIT = {1: 11, 0: 12}          # largest clique allowed: red (1) and blue (0)
NAME = {1: 'red', 0: 'blue'}


def fail(text):
    print('CHECK: FAIL -', text)
    sys.exit(1)


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def max_clique(adj, inside, best=0):
    """Size of the largest clique inside the set `inside` (branch and bound with a greedy colouring); at least `best`."""
    def expand(cand, size):
        nonlocal best
        order, left, colours = [], cand, 0
        while left:
            colours += 1
            free = left
            while free:
                b = free & -free
                v = b.bit_length() - 1
                order.append((v, colours))
                left ^= b
                free = (free ^ b) & ~adj[v]
        for v, c in reversed(order):
            if size + c <= best:
                return
            rest = cand & adj[v]
            if rest:
                expand(rest, size + 1)
            elif size + 1 > best:
                best = size + 1
            cand ^= 1 << v
    expand(inside, 0)
    return best


def maximal_cliques(adj, inside):
    """All maximal cliques of the graph restricted to `inside`, as sets of bits (Bron-Kerbosch with pivoting)."""
    stack = [(0, inside, 0)]
    while stack:
        r, p, x = stack.pop()
        if not p:
            if not x:
                yield r
            continue
        pivot = max(bits(p | x), key=lambda u: (p & adj[u]).bit_count())
        for v in bits(p & ~adj[pivot]):
            stack.append((r | 1 << v, p & adj[v], x & adj[v]))
            p ^= 1 << v
            x |= 1 << v


def orbit(start, perms):
    seen, todo = {start}, [start]
    while todo:
        v = todo.pop()
        for p in perms:
            if p[v] not in seen:
                seen.add(p[v])
                todo.append(p[v])
    return seen


# ---------------------------------------------------------------- the colouring M
chi = [-1] * Q
for x in range(1, Q):
    chi[x * x % Q] = 1
chi[0] = 0


def number(x, s):
    return x + (0 if s == 1 else Q) if x != INF else 2 * Q + (0 if s == 1 else 1)


POINT = [(x, 1) for x in range(Q)] + [(x, -1) for x in range(Q)] + [(INF, 1), (INF, -1)]


def colour(u, v):
    (x, s), (y, t) = POINT[u], POINT[v]
    if x == y:
        return 0
    return int(s * t * (1 if INF in (x, y) else chi[(x - y) % Q]) == 1)


M = [[colour(u, v) for v in range(N_M)] for u in range(N_M)]


def check_base():
    """No monochromatic K_11 in M."""
    g = next(g for g in range(2, Q) if pow(g, (Q - 1) // 2, Q) != 1 and pow(g, (Q - 1) // 199, Q) != 1)   # Q - 1 = 4 * 199
    shift = [number(x if x == INF else (x + 1) % Q, s) for x, s in POINT]
    scale = [number(x if x == INF else g * g * x % Q, s) for x, s in POINT]
    turn = [number(0, s) if x == INF else number(INF, s) if x == 0 else number(-pow(x, -1, Q) % Q, s * chi[x]) for x, s in POINT]
    swap = [number(x, -s) for x, s in POINT]
    for p in (shift, scale, turn, swap):
        if sorted(p) != list(range(N_M)):
            fail('not a permutation')
        pick = itemgetter(*p)
        for u in range(N_M):
            row = pick(M[p[u]])
            if any(a != b for v, (a, b) in enumerate(zip(row, M[u])) if v != u):
                fail('a permutation does not keep the colours of M')
    a = number(INF, 1)
    if len(orbit(a, (shift, turn, swap))) != N_M:
        fail('M: the permutations do not move every vertex to (oo, 1)')
    for c in (1, 0):
        adj = [sum(1 << v for v in range(N_M) if v != u and M[u][v] == c) for u in range(N_M)]
        if any(adj[number(x, 1)] & adj[number(x, -1)] for x in range(Q + 1)):
            fail('M: a clique with 3 vertices contains both (x, 1) and (x, -1)')
        s = 1 if c else -1                                   # the neighbours of (oo, 1) in colour c are the (x, s)
        first, second = number(0, s), number(1 if c else g, s)
        near = set(bits(adj[a])) - {number(INF, -1)}
        both = set(bits(adj[a] & adj[first]))
        if shift[a] != a or scale[a] != a or scale[first] != first or orbit(first, (shift,)) != near or orbit(second, (scale,)) != both:
            fail('M: the three vertices are not general')
        common = adj[a] & adj[first] & adj[second]
        size = 3 + max_clique(adj, common)
        print(f'M(797), {NAME[c]}: three vertices have {common.bit_count()} common neighbours; largest clique of M: {size}')
        if size > 10:
            fail('M has a monochromatic K_11')


def main():
    graph = sys.argv[1] if len(sys.argv) > 1 else 'graphs/r12_13_1706.txt'
    labels = sys.argv[2] if len(sys.argv) > 2 else 'graphs/r12_13_1706_labels.txt'
    rows = open(graph).read().split('\n')
    if rows.pop() != '':
        fail('the graph file does not end with a newline')
    n = len(rows)
    if any(len(r) != n or set(r) - {'0', '1'} for r in rows):
        fail('the graph file is not a square 0/1 matrix')
    if any(rows[i][i] != '0' for i in range(n)) or any(''.join(col) != r for col, r in zip(zip(*rows), rows)):
        fail('the matrix is not symmetric with zero diagonal')
    A = [[int(ch) for ch in r] for r in rows]

    label = [line.split() for line in open(labels).read().split('\n')[:-1]]
    if len(label) != n:
        fail('wrong number of labels')
    old = [i for i in range(n) if label[i][0] == 'old']
    new = [i for i in range(n) if label[i][0] != 'old']
    name = {i: int(label[i][1]) for i in range(n) if label[i][0] in ('old', 'copy')}
    if any(label[i][0] not in ('copy', 'allred', 'allblue') for i in new) or any(not 0 <= x < N_M for x in name.values()):
        fail('unknown label')
    names_old = [name[i] for i in old]
    removed = sorted(set(range(N_M)) - set(names_old))
    if len(set(names_old)) != len(old) or any(name[i] not in removed for i in new if i in name):
        fail('the old vertices are not different vertices of M, or a copy has an old name')
    pick_old, pick_name = itemgetter(*old), itemgetter(*names_old)
    for i in range(n):
        kind, have = label[i][0], pick_old(A[i])
        want = pick_name(M[name[i]]) if kind in ('old', 'copy') else (int(kind == 'allred'),) * len(old)
        if any(a != b for j, (a, b) in enumerate(zip(have, want)) if old[j] != i):
            fail(f'vertex {i} does not have the colours that its label says')
    count = {k: sum(l[0] == k for l in label) for k in ('old', 'copy', 'allred', 'allblue')}
    print(f'{n} vertices: {count["old"]} of M(797), {count["copy"]} copies of the {len(removed)} others, '
          f'{count["allred"]} allred, {count["allblue"]} allblue; all labels agree with the file')

    check_base()

    m = len(new)
    index = {x: k for k, x in enumerate(removed)}
    for c in (1, 0):
        adj = [sum(1 << b for b in range(m) if b != a and A[new[a]][new[b]] == c) for a in range(m)]
        top = max_clique(adj, (1 << m) - 1)
        inner = [sum(1 << k for k, y in enumerate(removed) if y != x and M[x][y] == c) for x in removed]
        memo = {0: 0}

        def w(d):
            """Largest clique of colour c of M in the set d of removed vertices."""
            if d not in memo:
                b = d & -d
                memo[d] = max(w(d ^ b), 1 + w(d & inner[b.bit_length() - 1]))
            return memo[d]

        other = 'allblue' if c else 'allred'
        inside = sum(1 << a for a in range(m) if label[new[a]][0] != other)
        copy = [1 << index[name[i]] if i in name else 0 for i in new]
        number_of, worst = 0, 0
        for s in maximal_cliques(adj, inside):
            d = 0
            for a in bits(s):
                d |= copy[a]
            number_of += 1
            worst = max(worst, 10 + s.bit_count() - w(d))
        print(f'{NAME[c]}: largest clique of new vertices {top}; {number_of} maximal cliques without {other} vertices, '
              f'with old vertices at most {worst}')
        if max(top, worst) > LIMIT[c]:
            fail(f'a {NAME[c]} clique with {LIMIT[c] + 1} vertices is not excluded')
    print(f'CHECK: PASS - no red K_{LIMIT[1] + 1} and no blue K_{LIMIT[0] + 1} on {n} vertices, so R({LIMIT[1] + 1},{LIMIT[0] + 1}) >= {n + 1}')


if __name__ == '__main__':
    main()
