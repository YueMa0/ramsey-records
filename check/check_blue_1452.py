#!/usr/bin/env python3
"""Check that graphs/r8_19_1452.txt has no blue K_19.  Standard library only; it reads nothing but the graph file.

usage: python3 check/check_blue_1452.py [graphs/r8_19_1452.txt]

The 1452 vertices are pairs (old vertex, position): vertex i < 1428 lies over the old vertex i mod 204, and the last 24
vertices lie over the old vertices EXTRA.  The vertices 0 to 203 are one copy of the old graph.  The script checks:

 1. the file is a symmetric 0/1 matrix with zero diagonal;
 2. over every old vertex there is no blue K_4;
 3. every blue clique X over one old vertex gets a set U(X) of |X| elements of {0,1,2}, such that U(X) and U(Y) are
    disjoint whenever X and Y lie over old vertices joined in red and all pairs between X and Y are blue;
 4. the old graph has no blue K_7.

Then there is no blue K_19.  Let Q be a blue clique and Q_v its part over the old vertex v.  For t = 0, 1, 2 let L_t be the
set of the old vertices v with t in U(Q_v).  By 3, two vertices of L_t are never joined in red, so L_t is a blue clique of
the old graph and has at most 6 vertices by 4.  So |Q| = |L_0| + |L_1| + |L_2| <= 18.

The sets U are not read from anywhere: for single vertices they are found by a search on the graph, and for pairs and
triples they follow (a pair must avoid the elements of all single vertices it has to be disjoint from).
"""
import sys
from itertools import combinations

EXTRA = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 44, 45, 48, 49, 182, 183, 186, 187]
OLD, COPIES = 204, 7
N = OLD * COPIES + len(EXTRA)


def fail(text):
    print('CHECK: FAIL')
    print(text)
    sys.exit(1)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else 'graphs/r8_19_1452.txt'
    rows = open(path).read().split()
    # 1. the matrix; blue[i] is the set of the blue neighbours of i as a bit mask
    if len(rows) != N or any(len(r) != N or set(r) - {'0', '1'} for r in rows):
        fail(f'expected {N} lines of {N} characters 0/1')
    if [''.join(c) for c in zip(*rows)] != rows or any(rows[i][i] != '0' for i in range(N)):
        fail('not symmetric with zero diagonal')
    full = (1 << N) - 1
    blue = [(full ^ int(r[::-1], 2)) & ~(1 << i) for i, r in enumerate(rows)]
    over = [[] for _ in range(OLD)]
    for i in range(N):
        over[i % OLD if i < OLD * COPIES else EXTRA[i - OLD * COPIES]].append(i)
    block = [sum(1 << i for i in b) for b in over]
    red_old = [[w for w in range(OLD) if w != v and rows[v][w] == '1'] for v in range(OLD)]

    # 2. the blue cliques over each old vertex
    cliques = []
    for b in over:
        c = [[(i,) for i in b]]
        while c[-1]:
            c.append([x + (j,) for x in c[-1] for j in b if j > x[-1] and all(blue[i] >> j & 1 for i in x)])
        if len(c) > 4:
            fail(f'a blue K_4 over one old vertex: {c[3][0]}')
        cliques.append([x for level in c for x in level])

    # 3a. one element for every vertex: vertices over old vertices joined in red and themselves joined in blue get
    #     different elements.  This is a 3-colouring of the graph `need`, found with backtracking.
    need = [0] * N
    for v in range(OLD):
        reds = sum(block[w] for w in red_old[v])
        for i in over[v]:
            need[i] = blue[i] & reds
    colour = three_colouring(need)
    if colour is None:
        fail('no assignment for the single vertices')

    # 3b. the sets of pairs and triples, and the test of all conditions
    classes = [sum(1 << i for i in range(N) if colour[i] == t) for t in range(3)]
    U, tested = {}, 0
    for v in range(OLD):
        reds = sum(block[w] for w in red_old[v])
        for x in cliques[v]:
            common = reds
            for i in x:
                common &= blue[i]                    # the vertices that must get an element outside U(x)
            used = [t for t in range(3) if common & classes[t]]
            if len(x) == 1:
                U[x] = {colour[x[0]]}
            else:
                free = [t for t in range(3) if t not in used]
                if len(free) < len(x):
                    fail(f'no set for {x}')
                U[x] = set(free[:len(x)])
            if U[x] & set(used):
                fail(f'the set of {x} meets that of a single vertex')
            tested += 1
    #     cliques X, Y with two or more vertices: |U(X)| + |U(Y)| > 3, so no such pair may be completely blue
    for v in range(OLD):
        for x in cliques[v]:
            if len(x) == 2:
                common = blue[x[0]] & blue[x[1]]
                for w in red_old[v]:
                    c = common & block[w]
                    pts = [j for j in over[w] if c >> j & 1]
                    for a, b in combinations(pts, 2):
                        if blue[a] >> b & 1:
                            fail(f'blue pairs {x} and {(a, b)} completely joined in blue')

    # 4. the old graph has no blue K_7
    old = (1 << OLD) - 1

    def clique(cand, k):
        if k == 0:
            return True
        while cand.bit_count() >= k:
            j = cand.bit_length() - 1
            cand ^= 1 << j
            if clique(cand & blue[j], k - 1):
                return True
        return False
    if clique(old, 7):
        fail('the old graph has a blue K_7')
    print(f'{N} vertices over {OLD} old vertices; {tested} blue cliques over single old vertices')
    print('RESULT: no blue K_19')
    print('CHECK: PASS')


def three_colouring(adj):
    """A proper colouring of the graph `adj` (bit masks) with the colours 0, 1, 2, or None: search with propagation."""
    n = len(adj)
    colour, allowed = [None] * n, [7] * n
    sys.setrecursionlimit(10000)

    def assign(i, t, trail):
        stack = [(i, t)]
        while stack:
            i, t = stack.pop()
            if colour[i] is not None:
                if colour[i] != t:
                    return False
                continue
            if not allowed[i] >> t & 1:
                return False
            colour[i] = t
            trail.append((i, None))
            m = adj[i]
            while m:
                b = m & -m
                m ^= b
                j = b.bit_length() - 1
                if colour[j] is None and allowed[j] >> t & 1:
                    trail.append((j, allowed[j]))
                    allowed[j] &= ~(1 << t)
                    if allowed[j] == 0:
                        return False
                    if allowed[j] & (allowed[j] - 1) == 0:
                        stack.append((j, allowed[j].bit_length() - 1))
                elif colour[j] == t:
                    return False
        return True

    def undo(trail):
        for i, old in reversed(trail):
            if old is None:
                colour[i] = None
            else:
                allowed[i] = old

    def solve():
        rest = [i for i in range(n) if colour[i] is None]
        if not rest:
            return True
        i = min(rest, key=lambda i: (allowed[i].bit_count(), -adj[i].bit_count()))
        for t in range(3):
            if allowed[i] >> t & 1:
                trail = []
                if assign(i, t, trail) and solve():
                    return True
                undo(trail)
        return False
    return colour if solve() else None


if __name__ == '__main__':
    main()
