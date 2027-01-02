"""Controls: wrong input must be noticed.

usage: python3 check/controls.py     (needs a C++ compiler; the last line is ALL CONTROLS PASS)

For each graph of cells.txt the program check_drawing must fail
  - if a pair is taken out of H that is needed; it prints nine points, and this program checks with the rules in expand.py that
    they are pairwise blue after the change, and not before;
  - if a pair is added to H so that H has a triangle;
  - if A is one too small or one too large;
  - if two points of B are exchanged in the order so that a pentagram arises (this program looks for such an exchange with its
    own search for pentagrams, which finds none in B itself).
For the lemma in README.md: B has four points and no edge, so a = 4.  If H consists of all six pairs, which is not allowed, then
plain.cpp finds 11 = a+7 pairwise red points.  If H is a cycle of length four, it finds 10 but not 11.
For plain.cpp: in the smallest graph it must find 8 pairwise blue points, and a+6 pairwise red points.
"""
import subprocess
import sys
import tempfile
from itertools import combinations
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import expand  # noqa: E402

HERE = Path(__file__).resolve().parent.parent
W = Path(tempfile.mkdtemp())
count = 0


def run(program, *args):
    r = subprocess.run([str(W / program), *map(str, args)], capture_output=True, text=True)
    return r.returncode, r.stdout


def check(ok, text):
    global count
    if not ok:
        sys.exit('CONTROL FAILED: ' + text)
    count += 1
    print('  ok:', text)


def must_fail(reason, text, *args):
    code, out = run('check_drawing', *args)
    check(code == 1 and out.endswith('CHECK: FAIL\n') and reason in out, text)
    return out


def blue(v, w, base, pairs):
    """the colour of the pair v, w of G, with the functions of expand.py"""
    v, w = min(v, w), max(v, w)
    x, y, p, q = v // 36, w // 36, expand.LABELS[v % 36], expand.LABELS[w % 36]
    if x == y:
        return expand.blue_same_base_point(p, q)
    return base[x][y] == '1' or expand.blue_later(p, q, (x, y) in pairs)


def pentagram(rows):
    """five points a < b < c < d < e with ac, ad, bd, be, ce joined, or None"""
    n = len(rows)
    nb = [{y for y in range(n) if rows[x][y] == '1'} for x in range(n)]
    for a in range(n):
        for c, d in combinations(sorted(y for y in nb[a] if y > a), 2):
            for b in nb[d]:
                if a < b < c:
                    for e in nb[b] & nb[c]:
                        if e > d:
                            return a, b, c, d, e
    return None


def exchanged(rows, pairs, x, y):
    f = list(range(len(rows)))
    f[x], f[y] = y, x
    return [''.join(rows[f[i]][f[j]] for j in range(len(rows))) for i in range(len(rows))], {tuple(sorted((f[i], f[j]))) for i, j in pairs}


def write(name, rows, pairs):
    (W / f'B{name}').write_text(f'{len(rows)}\n' + '\n'.join(rows) + '\n')
    (W / f'H{name}').write_text(''.join(f'{x} {y}\n' for x, y in sorted(pairs)))
    return W / f'B{name}', W / f'H{name}'


def matrix(files, name):
    subprocess.run([sys.executable, str(HERE / 'check/expand.py'), *map(str, files), str(W / name)], check=True, capture_output=True)
    return W / name


for program in ('check_drawing', 'plain'):
    subprocess.run(['c++', '-O3', '-std=c++17', '-o', str(W / program), str(HERE / f'check/{program}.cpp')], check=True)
cells = [line.split() for line in open(HERE / 'cells.txt') if not line.startswith('#')]
for s, n, a, kind, _ in cells:
    n, a = int(n), int(a)
    print(f'R(9,{s}) >= {36 * n + 1}')
    B, H = HERE / f'drawings/B{n}.txt', HERE / f'drawings/H{n}.txt'
    _, base = expand.read_base(B)
    pairs = expand.read_pairs(H, n, base)
    code, out = run('check_drawing', B, H, a)
    check(code == 0 and 'for example' in out.split('cannot be left out')[1], 'without changes the check passes')
    x, y = map(int, out.split('cannot be left out')[1].split('for example')[1].split()[:2])
    out = must_fail('blue clique with nine points', f'H without the pair {x} {y}', B, H, a, '--change', x, y)
    nine = list(map(int, out.split('nine points:')[1].split('\n')[0].split()))
    red_before = [(v, w) for v, w in combinations(nine, 2) if not blue(v, w, base, pairs)]
    check(len(set(nine)) == 9 and all(blue(v, w, base, pairs - {(x, y)}) for v, w in combinations(nine, 2)) and len(red_before) == 1,
          'the nine points are pairwise blue after this change, and one pair of them is red before it')
    near = [set() for _ in range(n)]
    for u, v in pairs:
        near[u].add(v)
        near[v].add(u)
    x, y = next((u, v) for u, v in combinations(range(n), 2) if base[u][v] == '0' and (u, v) not in pairs and near[u] & near[v])
    must_fail('H has a triangle', f'H with the pair {x} {y}', B, H, a, '--change', x, y)
    must_fail('independence number', f'A = {a - 1}', B, H, a - 1)
    must_fail('independence number', f'A = {a + 1}', B, H, a + 1)
    check(pentagram(base) is None, 'a second search finds no pentagram in B')
    x, y = next((u, u + d) for d in range(1, n) for u in range(n - d) if pentagram(exchanged(base, pairs, u, u + d)[0]))
    must_fail('B has a pentagram', f'points {x} and {y} exchanged', *write('x', *exchanged(base, pairs, x, y)), a)

print('the lemma: four points without edges')
empty = ['0000'] * 4
bad = matrix(write('bad', empty, set(combinations(range(4), 2))), 'matrix_bad')
good = matrix(write('good', empty, {(0, 1), (1, 2), (2, 3), (0, 3)}), 'matrix_good')
check(run('plain', bad, 0, 11, '--symmetries')[0] == 1, 'H with all six pairs: 11 pairwise red points')
check(run('plain', good, 0, 10, '--symmetries')[0] == 1, 'H a cycle of length four: 10 pairwise red points')
check(run('plain', good, 0, 11)[0] == 0, 'H a cycle of length four: no 11 pairwise red points')
s, n, a = min((list(map(int, c[:3])) for c in cells), key=lambda c: c[1])
print(f'the graph with {36 * n} points')
m = matrix((HERE / f'drawings/B{n}.txt', HERE / f'drawings/H{n}.txt'), 'matrix')
check(run('plain', m, 1, 8)[0] == 1, '8 pairwise blue points')
check(run('plain', m, 0, a + 6)[0] == 1, f'{a + 6} pairwise red points')
subprocess.run(['rm', '-rf', str(W)])
print(f'{count} tests: ALL CONTROLS PASS')
