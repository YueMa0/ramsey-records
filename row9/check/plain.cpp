// plain: an exhaustive search for a clique with K points in one colour of a 0/1 matrix.
// The program knows nothing about the construction of the graph: it reads the matrix and nothing else.
//
// usage:  plain MATRIX COLOUR K [--symmetries] [--steps FIRST LAST]
//
//   MATRIX   lines of N characters 0 and 1 (a first line with the number N is allowed)
//   COLOUR   1 or 0: two points are joined if the matrix has this character for them
//   K        the number of points of the clique
//   --symmetries         save time with symmetries, see below
//   --steps FIRST LAST   only the steps FIRST, ..., LAST-1, to divide a long run into parts
//
// In each step the program takes the point v that has the fewest neighbours among the points that are left, looks for a
// clique that contains v and K-1 other points that are left, and removes v.  After all steps every clique with K points has
// been looked for.
//
// The search inside a set P of candidates for a clique with m points: divide P into classes of points that are pairwise not
// joined, one class after the other, each one by a greedy choice.  The points of the first m-1 classes contain no clique with
// m points.  So it is enough to try the points of the other classes as members of the clique, one after the other.
//
// With --symmetries the program first tries the permutations of the following kind: divide the points 0, 1, 2, ... into blocks
// of b consecutive points and turn every block by d points.  It compares the whole matrix with the permuted one, and keeps
// the permutations that change nothing.  If there is no clique with K points that contains v, then there is none that
// contains a point to which these permutations move v.  So a step can remove all these points at once.
//
// Exit code: 0 no clique, 1 a clique was found (it is printed), 2 wrong input.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using std::string; using std::vector;

const int MAXWORDS = 80;                                // at most 64 * 80 points

// Sets of points are rows of bits.  f is called for each point of the set p, in increasing order.
template <class Function> void each(const uint64_t *p, int words, Function f) {
    for (int k = 0; k < words; k++)
        for (uint64_t q = p[k]; q; q &= q - 1) f(64 * k + __builtin_ctzll(q));
}
void add(uint64_t *p, int v) { p[v / 64] |= 1ULL << (v % 64); }
void remove(uint64_t *p, int v) { p[v / 64] &= ~(1ULL << (v % 64)); }

struct Graph {                                          // row(v): the neighbours of v;  name[v]: the number of v in the matrix
    int n, words;
    vector<uint64_t> bits;
    vector<int> name;
    explicit Graph(int n) : n(n), words((n + 63) / 64), bits((size_t)n * words), name(n) {}
    uint64_t *row(int v) { return &bits[(size_t)v * words]; }
    const uint64_t *row(int v) const { return &bits[(size_t)v * words]; }
    int neighbours(int v, const uint64_t *p) const {
        int d = 0;
        for (int k = 0; k < words; k++) d += __builtin_popcountll(row(v)[k] & p[k]);
        return d;
    }
};

// The graph on the points of p with new numbers.  A point with few neighbours comes late; this makes the classes larger.
Graph part(const Graph &g, const uint64_t *p) {
    const int W = g.words;
    vector<int> list, degree(g.n), place(g.n);
    each(p, W, [&](int v) { list.push_back(v); degree[v] = g.neighbours(v, p); });
    vector<uint64_t> rest(p, p + W), nb(W);
    Graph h(list.size());
    for (int k = h.n - 1; k >= 0; k--) {
        int b = 0;
        for (int i = 1; i <= k; i++) if (degree[list[i]] < degree[list[b]]) b = i;
        std::swap(list[b], list[k]);
        remove(rest.data(), list[k]);
        for (int j = 0; j < W; j++) nb[j] = rest[j] & g.row(list[k])[j];
        each(nb.data(), W, [&](int u) { degree[u]--; });
        place[list[k]] = k;
        h.name[k] = g.name[list[k]];
    }
    for (int k = 0; k < h.n; k++) {
        for (int j = 0; j < W; j++) nb[j] = p[j] & g.row(list[k])[j];
        each(nb.data(), W, [&](int u) { add(h.row(k), place[u]); });
    }
    return h;
}

long long nodes = 0;
vector<int> clique;                                     // the points taken so far, as numbers in the matrix
vector<int> to_try;                                     // the points that are still to be tried, for all levels

bool search_part(const Graph &g, const uint64_t *p, int m, int rebuild);

// Is there a clique with m points inside p?  p is destroyed.  rebuild > 0: make the candidates into a smaller graph before
// the search goes on; this is only a question of speed.
bool search(const Graph &g, uint64_t *p, int m, int rebuild) {
    nodes++;
    const int W = g.words;
    const size_t start = to_try.size();
    uint64_t rest[MAXWORDS], q[MAXWORDS];
    std::copy(p, p + W, rest);
    int low = 0;
    for (int c = 1;; c++) {                             // class number c, built from the points that are in no class yet
        while (low < W && !rest[low]) low++;
        if (low == W) break;
        std::copy(rest + low, rest + W, q + low);
        for (int k = low; k < W; k++)
            while (q[k]) {
                const int v = 64 * k + __builtin_ctzll(q[k]);
                const uint64_t *a = g.row(v);
                remove(rest, v);
                remove(q, v);
                for (int j = k; j < W; j++) q[j] &= ~a[j];
                if (c >= m) to_try.push_back(v);
            }
    }
    bool found = false;
    while (to_try.size() > start) {
        const int v = to_try.back();
        to_try.pop_back();
        clique.push_back(g.name[v]);
        if (m == 1) { found = true; break; }
        uint64_t next[MAXWORDS];
        int size = 0;
        const uint64_t *a = g.row(v);
        for (int j = 0; j < W; j++) { next[j] = p[j] & a[j]; size += __builtin_popcountll(next[j]); }
        if (size >= m - 1) found = rebuild > 0 ? search_part(g, next, m - 1, rebuild - 1) : search(g, next, m - 1, 0);
        if (found) break;
        clique.pop_back();
        remove(p, v);
    }
    to_try.resize(start);
    return found;
}

bool search_part(const Graph &g, const uint64_t *p, int m, int rebuild) {
    Graph h = part(g, p);
    uint64_t whole[MAXWORDS] = {};
    for (int v = 0; v < h.n; v++) add(whole, v);
    return search(h, whole, m, rebuild);
}

// Turn every block of b points by d points: is the matrix the same?
bool is_symmetry(const vector<string> &m, int b, int d) {
    const int n = m.size();
    auto turned = [&](int v) { return v - v % b + (v % b + d) % b; };
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (m[i][j] != m[turned(i)][turned(j)]) return false;
    return true;
}

int main(int argc, char **argv) {
    vector<string> arg(argv + 1, argv + argc), m;
    bool symmetries = false;
    int first = 0, last = 1 << 30;
    for (size_t k = 0; k < arg.size();) {
        if (arg[k] == "--symmetries") { symmetries = true; arg.erase(arg.begin() + k); }
        else if (arg[k] == "--steps" && k + 2 < arg.size()) {
            first = atoi(arg[k + 1].c_str());
            last = atoi(arg[k + 2].c_str());
            arg.erase(arg.begin() + k, arg.begin() + k + 3);
        } else k++;
    }
    if (arg.size() != 3) { std::cerr << "usage: plain MATRIX COLOUR K [--symmetries] [--steps FIRST LAST]\n"; return 2; }
    std::ifstream file(arg[0]);
    for (string s; file >> s;) m.push_back(s);
    if (m.size() > 1 && m[0].size() != m[1].size()) m.erase(m.begin());                   // the line with the number of points
    const int n = m.size(), K = atoi(arg[2].c_str());
    const char colour = arg[1][0];
    if (n == 0 || n > 64 * MAXWORDS || K < 2 || (colour != '0' && colour != '1')) { std::cerr << "wrong input\n"; return 2; }
    Graph g(n);
    long long pairs = 0;
    for (int i = 0; i < n; i++) {
        if ((int)m[i].size() != n) { std::cerr << "wrong input\n"; return 2; }
        g.name[i] = i;
        for (int j = 0; j < n; j++) {
            if ((m[i][j] != '0' && m[i][j] != '1') || m[i][j] != m[j][i]) { std::cerr << "the matrix is not symmetric\n"; return 2; }
            if (i != j && m[i][j] == colour) { add(g.row(i), j); pairs += i < j; }
        }
    }
    printf("%d points, %lld pairs with %c; is there a clique with %d points?\n", n, pairs, colour, K);

    // group[v]: the smallest point to which the symmetries move v (without symmetries v itself)
    vector<int> group(n);
    for (int v = 0; v < n; v++) group[v] = v;
    vector<std::pair<int, int>> kept;
    if (symmetries)
        for (int b = 2; b <= n; b++)
            for (int d = 1; d < b; d++)
                if (n % b == 0 && b % d == 0 && is_symmetry(m, b, d)) {
                    printf("symmetry: turn every block of %d points by %d\n", b, d);
                    kept.push_back({b, d});
                }
    for (bool again = true; again;) {
        again = false;
        for (auto [b, d] : kept)
            for (int v = 0; v < n; v++) {
                const int w = v - v % b + (v % b + d) % b, s = std::min(group[v], group[w]);
                if (group[v] != s || group[w] != s) { group[v] = group[w] = s; again = true; }
            }
    }
    int steps = 0;
    for (int v = 0; v < n; v++) steps += group[v] == v;
    last = std::min(last, steps);
    printf("%d steps, this run does the steps %d to %d\n", steps, first, last - 1);
    fflush(stdout);

    uint64_t left[MAXWORDS] = {}, next[MAXWORDS];
    for (int v = 0; v < n; v++) add(left, v);
    vector<char> done(n, 0);
    for (int step = 0; step < last; step++) {
        int v = -1, fewest = n;
        for (int u = 0; u < n; u++)
            if (!done[u] && group[u] == u) { const int d = g.neighbours(u, left); if (d < fewest) { fewest = d; v = u; } }
        if (step >= first) {
            for (int k = 0; k < g.words; k++) next[k] = left[k] & g.row(v)[k];
            clique.assign(1, v);
            if (search_part(g, next, K - 1, K > 12 ? 2 : 1)) {
                std::sort(clique.begin(), clique.end());
                printf("CLIQUE FOUND:");
                for (int x : clique) printf(" %d", x);
                printf("\n");
                for (int x : clique) for (int y : clique) if (x != y && m[x][y] != colour) { printf("internal error\n"); return 2; }
                return 1;
            }
            if (step % 20 == 0) fprintf(stderr, "step %d, %lld nodes, %.0f s\n", step, nodes, (double)clock() / CLOCKS_PER_SEC);
        }
        for (int u = 0; u < n; u++) if (group[u] == v) { done[u] = 1; remove(left, u); }
    }
    printf("NO CLIQUE with %d points (steps %d to %d of %d, %lld nodes, %.0f s)\n", K, first, last - 1, steps, nodes, (double)clock() / CLOCKS_PER_SEC);
    return 0;
}
