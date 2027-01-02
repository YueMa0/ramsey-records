"""Write the graph G with 36n points that is described in README.md, from the base graph B and the graph H.

usage: python3 check/expand.py BASE PAIRS [OUTPUT] [--change x y]

BASE    first line n, then n lines of n characters: character y of line x is 1 if the points x and y are joined in B
PAIRS   one line "x y" with x < y for each pair of H
OUTPUT  first line 36n, then 36n lines of 36n characters: 1 for a blue pair (joined in G), 0 for a red pair and on the
        diagonal.  The point (x; s, i, t, c) has the number 36x + 18s + 6i + 3t + c.
--change x y   for the controls: take the pair x y out of H, or put it into H if it is not there

The program prints the number of points and of blue pairs, and the SHA-256 value of OUTPUT (also if OUTPUT is missing).
It uses only the standard library of Python (3.10 or later).
"""
import hashlib
import sys

LABELS = [(s, i, t, c) for s in range(2) for i in range(3) for t in range(2) for c in range(3)]   # in the order of the numbers


def first(p, q):
    """condition I for a point with label p and a later point with label q: same s, and i goes up by one modulo 3"""
    return p[0] == q[0] and q[1] == (p[1] + 1) % 3


def second(p, q):
    """condition C: same t, and c goes up by one modulo 3"""
    return p[2] == q[2] and q[3] == (p[3] + 1) % 3


def blue_same_base_point(p, q):
    if p[0] != q[0]:
        return True
    if p[1] == q[1]:
        return p[2] != q[2]
    return second(p, q) if p[1] < q[1] else second(q, p)


def blue_later(p, q, in_h):
    """p lies over x, q over y, x < y, and x y is not an edge of B"""
    both = first(p, q) and second(p, q)
    return (first(p, q) or second(p, q)) and not (both and in_h)


def rows_of(f):
    """for every label p the 36 characters f(p, q), q running through the labels"""
    return [''.join('1' if f(p, q) else '0' for q in LABELS) for p in LABELS]


EDGE = rows_of(lambda p, q: True)
SAME = rows_of(blue_same_base_point)
# first index: is the pair in H; second index: is the row's point the earlier one
OPEN = {(h, True): rows_of(lambda p, q: blue_later(p, q, h)) for h in (False, True)}
OPEN |= {(h, False): rows_of(lambda p, q: blue_later(q, p, h)) for h in (False, True)}


def read_base(name):
    lines = open(name).read().split()
    n, rows = int(lines[0]), lines[1:]
    assert len(rows) == n and all(len(r) == n and set(r) <= {'0', '1'} for r in rows), 'BASE has the wrong form'
    assert all(rows[x][x] == '0' and rows[x][y] == rows[y][x] for x in range(n) for y in range(n)), 'BASE is not symmetric'
    return n, rows


def read_pairs(name, n, base):
    pairs = set()
    for line in open(name):
        if line.strip():
            x, y = map(int, line.split())
            assert 0 <= x < y < n and base[x][y] == '0' and (x, y) not in pairs, f'the pair {x} {y} cannot be in H'
            pairs.add((x, y))
    return pairs


def main(args):
    change = None
    if '--change' in args:
        k = args.index('--change')
        change = (int(args[k + 1]), int(args[k + 2]))
        args = args[:k] + args[k + 3:]
    if len(args) not in (2, 3):
        sys.exit(__doc__)
    n, base = read_base(args[0])
    pairs = read_pairs(args[1], n, base)
    if change:
        assert change[0] < change[1] < n and base[change[0]][change[1]] == '0', 'this pair cannot be changed'
        pairs ^= {change}
    digest, blue = hashlib.sha256(), 0
    out = open(args[2], 'w') if len(args) == 3 else None
    def write(text):
        digest.update(text.encode())
        if out:
            out.write(text)
    write(f'{36 * n}\n')
    for x in range(n):
        blocks = [SAME if x == y else EDGE if base[x][y] == '1' else OPEN[(min(x, y), max(x, y)) in pairs, x < y] for y in range(n)]
        for p in range(36):
            row = ''.join(b[p] for b in blocks)
            blue += row.count('1')
            write(row + '\n')
    if out:
        out.close()
    print(f'{36 * n} points, {blue // 2} blue pairs, SHA-256 {digest.hexdigest()}')


if __name__ == '__main__':
    main(sys.argv[1:])
