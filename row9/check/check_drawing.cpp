// check_drawing: the checks for one bound R(9,s) >= 36n+1 of this folder that need only the small files in drawings/.
//
// usage:  check_drawing BASE PAIRS A [COLOURS] [--change x y]
//
//   BASE      the base graph B: first line n, then n lines of n characters; character y of line x is 1 if x and y are joined
//   PAIRS     the graph H: one line "x y" with x < y for each pair
//   A         the independence number of B
//   COLOURS   (optional) n characters 0 or 1: a colour for each point of B
//   --change x y   for the controls: take the pair x y out of H, or put it into H if it is not there
//
// G is the graph with 36n points that README.md describes.  Blue pairs are the pairs that are joined in G, red pairs the
// others.  G0 is the same graph before the recolouring.  The program checks:
//
//   1. B has no triangle and no pentagram, that is, no points A < B < C < D < E with the edges AC, AD, BD, BE, CE;
//   2. the largest independent set of B has exactly A points, and A >= 3;
//   3. no pair of H is an edge of B, and H has no triangle; if COLOURS is given, H consists of all pairs of points that have
//      different colours and are not joined in B;
//   4. G has no blue clique with nine points.
//
// The lemma in README.md says: if 2 and 3 hold, a red clique of G has at most A+6 points.  So 1 to 4 give R(9,A+7) >= 36n+1.
//
// How part 4 works.  Let K be a blue clique of G0 with nine points.  The short label of the point (x; s,i,t,c) is (i,c).
// For short labels r = (i,c) and r' = (i',c') write r -> r' if i' = i+1 or c' = c+1 (modulo 3).
//
//   (a) Suppose first that the nine base points are different, x_1 < ... < x_9, with the short labels r_1, ..., r_9.  Then for
//       all j < k the points x_j and x_k are joined in B, or r_j -> r_k.
//   (b) If some base points are equal, this is still true with x_1 <= ... <= x_9 for suitable short labels.  The function
//       short_labels chooses them, and the function check_short_labels goes through all cases.
//   (c) Let F be the graph on the places 1, ..., 9 in which j < k are joined if not r_j -> r_k.  Joined places have joined
//       base points, so F has no triangle and no pentagram.  (If two of the five points of a pentagram of F had the same base
//       point, three of its edges would give a triangle in B.)  F does not change if one number is added to all i, or one
//       number to all c; so we may assume r_1 = (0,0).  The function list_words lists all sequences r_1, ..., r_9 of this
//       kind.  There are 1674 of them, and they have 828 different graphs F.
//   (d) For each of these graphs F the program finds all sequences x_1 <= ... <= x_9 in which joined places have joined base
//       points.  If two of the nine points were equal, it would report this and fail.  This does not happen for our graphs, so
//       the nine base points of K are different and r_1, ..., r_9 are the true short labels.
//   (e) For each such sequence the program goes through all choices of the sides s_1, ..., s_9 and t_1, ..., t_9 for which the
//       nine points are pairwise blue in G0.  (s_1 = t_1 = 0 is enough: the colours do not change if 0 and 1 are exchanged in all
//       s, or in all t.)  In each of these nine-cliques at least one pair must be recoloured.
//
// The program prints CHECK: PASS or CHECK: FAIL.  It was written for at most 192 points; no library is needed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using std::array; using std::pair; using std::string; using std::vector;

const int MAXN = 192;

// ---------------------------------------------------------------- sets of points of B

struct Set {
    uint64_t w[MAXN / 64] = {};
    bool has(int v) const { return w[v / 64] >> (v % 64) & 1; }
    void add(int v) { w[v / 64] |= 1ULL << (v % 64); }
    void remove(int v) { w[v / 64] &= ~(1ULL << (v % 64)); }
    bool empty() const { return !(w[0] | w[1] | w[2]); }
    int size() const { return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]); }
    int first() const { for (int q = 0; q < 3; q++) if (w[q]) return 64 * q + __builtin_ctzll(w[q]); return -1; }
};
Set both(const Set &a, const Set &b) { Set r; for (int q = 0; q < 3; q++) r.w[q] = a.w[q] & b.w[q]; return r; }
Set minus(const Set &a, const Set &b) { Set r; for (int q = 0; q < 3; q++) r.w[q] = a.w[q] & ~b.w[q]; return r; }

int n;
vector<Set> edge, inH;             // edge[x]: the points joined to x in B;  inH[x]: the points joined to x in H
vector<Set> from, upto;            // from[x] = {x, x+1, ..., n-1},  upto[x] = {0, 1, ..., x}
Set all;

void fail(const string &why) { std::cout << why << "\nCHECK: FAIL\n"; exit(1); }

// ---------------------------------------------------------------- part 1

void check_triangles_and_pentagrams() {
    int edges = 0;
    for (int x = 0; x < n; x++)
        for (int y = x + 1; y < n; y++)
            if (edge[x].has(y)) {
                edges++;
                if (!both(edge[x], edge[y]).empty()) fail("B has a triangle");
            }
    for (int a = 0; a < n; a++)
        for (int c = a + 1; c < n; c++)
            if (edge[a].has(c))
                for (int b = a + 1; b < c; b++)
                    for (int d = c + 1; d < n; d++)
                        if (edge[a].has(d) && edge[b].has(d))
                            for (int e = d + 1; e < n; e++)
                                if (edge[b].has(e) && edge[c].has(e)) fail("B has a pentagram");
    printf("B: %d points, %d edges, no triangle, no pentagram\n", n, edges);
}

// ---------------------------------------------------------------- part 2

int best;                          // the size of the largest independent set found so far
vector<int> best_set, taken;
long nodes;

// The number of edges in a set of disjoint edges inside p.  An independent set has at most one end of each of them.
int disjoint_edges(Set p) {
    int m = 0;
    for (int v; (v = p.first()) >= 0;) {
        p.remove(v);
        Set q = both(p, edge[v]);
        int partner = -1, fewest = MAXN;
        for (int u; (u = q.first()) >= 0;) {     // the neighbour that has the fewest neighbours left
            q.remove(u);
            int k = both(p, edge[u]).size();
            if (k < fewest) { fewest = k; partner = u; }
        }
        if (partner >= 0) { p.remove(partner); m++; }
    }
    return m;
}

// Looks for independent sets that consist of the points in taken and of points of p, and have more than best points.
void independent(Set p) {
    nodes++;
    const size_t before = taken.size();
    int v = -1, most = -1;
    for (bool again = true; again;) {            // a point with at most one neighbour in p can always be taken
        again = false; v = -1; most = -1;
        for (Set q = p; !q.empty();) {
            int u = q.first();
            q.remove(u);
            if (!p.has(u)) continue;
            Set nb = both(p, edge[u]);
            int k = nb.size();
            if (k <= 1) {
                taken.push_back(u);
                p.remove(u);
                if (k == 1) { p = minus(p, nb); again = true; }
            } else if (k > most) { most = k; v = u; }
        }
    }
    if (p.empty()) {
        if ((int)taken.size() > best) { best = taken.size(); best_set = taken; }
    } else if ((int)taken.size() + p.size() - disjoint_edges(p) > best) {
        p.remove(v);                             // v has the most neighbours in p: first the sets with v, then the others
        taken.push_back(v);
        independent(minus(p, edge[v]));
        taken.pop_back();
        independent(p);
    }
    taken.resize(before);
}

void check_independence_number(int a) {
    if (a < 3) fail("the lemma needs A >= 3");
    best = a - 1;                                // only sets with at least a points matter
    independent(all);
    if (best != a) fail("the independence number of B is not " + std::to_string(a));
    for (int x : best_set) for (int y : best_set) if (edge[x].has(y)) fail("internal error");
    std::sort(best_set.begin(), best_set.end());
    printf("the largest independent set of B has %d points, for example", a);
    for (int x : best_set) printf(" %d", x);
    printf("  (%ld steps)\n", nodes);
}

// ---------------------------------------------------------------- part 3

void check_h(const string &colours) {
    int pairs = 0;
    for (int x = 0; x < n; x++)
        for (int y = x + 1; y < n; y++) {
            if (inH[x].has(y)) {
                pairs++;
                if (edge[x].has(y)) fail("a pair of H is an edge of B");
                if (!both(inH[x], inH[y]).empty()) fail("H has a triangle");
            }
            if (!colours.empty() && inH[x].has(y) != (colours[x] != colours[y] && !edge[x].has(y)))
                fail("H does not belong to the colours");
        }
    printf("H: %d pairs, no edge of B among them, no triangle%s\n", pairs, colours.empty() ? "" : "; they belong to the two colours");
}

// ---------------------------------------------------------------- part 4: labels

struct Label { int s, i, t, c; };
struct Short { int i, c; };

bool up(int a, int b) { return b == (a + 1) % 3; }
bool condition_I(Label p, Label q) { return p.s == q.s && up(p.i, q.i); }          // p belongs to the earlier base point
bool condition_C(Label p, Label q) { return p.t == q.t && up(p.c, q.c); }
bool matched(Label p, Label q) { return condition_I(p, q) || condition_C(p, q); }  // blue in G0 if the base points are not joined
bool arrow(Short r, Short q) { return up(r.i, q.i) || up(r.c, q.c); }

bool blue_same_base_point(Label p, Label q) {
    if (p.s != q.s) return true;
    if (p.i == q.i) return p.t != q.t;
    return p.i < q.i ? condition_C(p, q) : condition_C(q, p);
}

// (b): the short labels for the points of a blue clique over one base point, in a suitable order.
vector<Short> short_labels(const vector<Label> &k) {
    auto plus = [](int a, int b) { return (a + b) % 3; };
    Label p = k[0];
    if (k.size() == 1) return {{p.i, p.c}};
    if (k.size() == 2) {
        Label q = k[1];
        Short a{p.i, p.c}, b{q.i, q.c};
        if (arrow(a, b)) return {a, b};
        if (arrow(b, a)) return {b, a};
        // the two short labels are equal: change c if s is equal, otherwise change i
        return p.s == q.s ? vector<Short>{a, {p.i, plus(p.c, 1)}} : vector<Short>{a, {plus(p.i, 1), p.c}};
    }
    if (k.size() == 3) {                         // a and b have the same s, and d has the other one
        Label a = k[0], b = k[1], d = k[2];
        if (a.s != b.s) { if (a.s == d.s) std::swap(b, d); else std::swap(a, d); }
        int i = a.i == b.i || d.c == b.c ? a.i : b.i;
        return {{i, d.c}, {i, plus(d.c, 1)}, {plus(i, 1), d.c}};
    }
    return {{0, 0}, {0, 1}, {1, 0}, {1, 1}};
}

// Every clique over x is compared with every clique over a later base point y that is not joined to x: if all pairs between
// them are blue in G0, then r -> r' for every short label r of the first and every short label r' of the second clique.
void check_short_labels() {
    vector<Label> labels;
    for (int s = 0; s < 2; s++) for (int i = 0; i < 3; i++) for (int t = 0; t < 2; t++) for (int c = 0; c < 3; c++) labels.push_back({s, i, t, c});
    auto cliques = [](const vector<Label> &points) {
        vector<vector<Label>> found;
        vector<Label> k;
        std::function<void(size_t)> grow = [&](size_t start) {
            if (!k.empty()) found.push_back(k);
            for (size_t j = start; j < points.size(); j++) {
                bool ok = true;
                for (Label p : k) ok = ok && blue_same_base_point(p, points[j]);
                if (ok) { k.push_back(points[j]); grow(j + 1); k.pop_back(); }
            }
        };
        grow(0);
        return found;
    };
    auto list = cliques(labels);
    long pairs = 0;
    for (auto &k : list) {
        if (k.size() > 4) fail("more than four pairwise blue points over one base point");
        auto r = short_labels(k);
        if (r.size() != k.size()) fail("internal error");
        for (size_t j = 0; j < r.size(); j++) for (size_t l = j + 1; l < r.size(); l++) if (!arrow(r[j], r[l])) fail("short labels: wrong order");
        vector<Label> later;
        for (Label q : labels) {
            bool ok = true;
            for (Label p : k) ok = ok && matched(p, q);
            if (ok) later.push_back(q);
        }
        for (auto &k2 : cliques(later)) {
            pairs++;
            for (Short a : r) for (Short b : short_labels(k2)) if (!arrow(a, b)) fail("short labels: wrong for two base points");
        }
    }
    printf("short labels: %zu cliques over one base point and %ld pairs of cliques, all in order\n", list.size(), pairs);
}

// ---------------------------------------------------------------- part 4: words and their places in B

typedef array<int, 9> Graph9;                    // bit k of the entry j is 1 if the places j and k are joined
typedef array<Short, 9> Word;
std::map<Graph9, vector<Word>> words;            // the words that belong to each graph F

void list_words(int length, Word &word, const Graph9 &f) {
    if (length == 9) { words[f].push_back(word); return; }
    for (int i = 0; i < 3; i++)
        for (int c = 0; c < 3; c++) {
            word[length] = {i, c};
            int nb = 0;                          // the earlier places that are joined to the new one
            for (int j = 0; j < length; j++) if (!arrow(word[j], word[length])) nb |= 1 << j;
            bool ok = true;
            for (int j = 0; j < length; j++) if (nb >> j & 1 && f[j] & nb) ok = false;            // a triangle
            for (int c_ = 0; c_ < length && ok; c_++) if (nb >> c_ & 1)                          // a pentagram whose E is the new place
                for (int b = 0; b < c_ && ok; b++) if (nb >> b & 1)
                    for (int d = c_ + 1; d < length; d++)
                        if (f[d] >> b & 1 && f[d] & f[c_] & ((1 << b) - 1)) ok = false;
            if (!ok) continue;
            Graph9 g = f;
            g[length] = nb;
            for (int j = 0; j < length; j++) if (nb >> j & 1) g[j] |= 1 << length;
            list_words(length + 1, word, g);
        }
}

long places, cliques9;                           // sequences x_1, ..., x_9 found; nine-cliques of G0 with first label (0,0,0,0)
std::set<pair<int, int>> needed;                 // pairs of H that are the only recoloured pair of a nine-clique

// (e): all sides for one word at the places x
void check_sides(const array<int, 9> &x, const Word &word) {
    array<Label, 9> p;
    std::function<void(int)> choose = [&](int k) {
        if (k == 9) {
            cliques9++;
            int recoloured = 0;
            pair<int, int> where;
            for (int j = 0; j < 9; j++)
                for (int l = j + 1; l < 9; l++)
                    if (inH[x[j]].has(x[l]) && condition_I(p[j], p[l]) && condition_C(p[j], p[l])) { recoloured++; where = {x[j], x[l]}; }
            if (recoloured == 1) needed.insert(where);
            if (recoloured == 0) {
                string points;
                for (int j = 0; j < 9; j++) points += " " + std::to_string(36 * x[j] + 18 * p[j].s + 6 * p[j].i + 3 * p[j].t + p[j].c);
                fail("blue clique with nine points:" + points);
            }
            return;
        }
        for (int s = 0; s < (k ? 2 : 1); s++)
            for (int t = 0; t < (k ? 2 : 1); t++) {
                p[k] = {s, word[k].i, t, word[k].c};
                bool ok = true;
                for (int j = 0; j < k && ok; j++) ok = edge[x[j]].has(x[k]) || matched(p[j], p[k]);
                if (ok) choose(k + 1);
            }
    };
    choose(0);
}

// (d): all x_1 <= ... <= x_9 in which joined places of f have joined base points.  may[k]: the points still possible for place k.
void find_places(const Graph9 &f, const vector<Word> &list, int placed, const array<Set, 9> &may, array<int, 9> &x) {
    if (placed == 0x1FF) {
        places++;
        for (int k = 1; k < 9; k++) if (x[k] == x[k - 1]) fail("equal base points: this program cannot decide");
        for (auto &w : list) check_sides(x, w);
        return;
    }
    int k = -1, fewest = MAXN + 1;               // the open place with the fewest possible points
    for (int j = 0; j < 9; j++)
        if (!(placed >> j & 1) && may[j].size() < fewest) { fewest = may[j].size(); k = j; }
    for (Set q = may[k]; !q.empty();) {
        int v = q.first();
        q.remove(v);
        x[k] = v;
        array<Set, 9> next = may;
        bool ok = true;
        for (int j = 0; j < 9 && ok; j++)
            if (!(placed >> j & 1) && j != k) {
                next[j] = both(next[j], j > k ? from[v] : upto[v]);
                if (f[k] >> j & 1) next[j] = both(next[j], edge[v]);
                ok = !next[j].empty();
            }
        if (ok) find_places(f, list, placed | 1 << k, next, x);
    }
}

void check_no_blue_nine_clique() {
    check_short_labels();
    Word word{};
    list_words(1, word, Graph9{});
    size_t total = 0;
    for (auto &w : words) total += w.second.size();
    printf("words: %zu, with %zu different graphs F\n", total, words.size());
    array<Set, 9> may;
    may.fill(all);
    array<int, 9> x{};
    for (auto &w : words) find_places(w.first, w.second, 0, may, x);
    printf("places of the graphs F in B: %ld, all with nine different points\n", places);
    printf("blue nine-cliques before the recolouring: %ld = 36 * %ld; each has a recoloured pair\n", 36 * cliques9, cliques9);
    if (!needed.empty())
        printf("pairs of H that cannot be left out: %zu, for example %d %d\n", needed.size(), needed.begin()->first, needed.begin()->second);
}

// ---------------------------------------------------------------- input

int main(int argc, char **argv) {
    vector<string> arg(argv + 1, argv + argc);
    int cx = -1, cy = -1;
    for (size_t k = 0; k + 2 < arg.size(); k++)
        if (arg[k] == "--change") {
            cx = atoi(arg[k + 1].c_str());
            cy = atoi(arg[k + 2].c_str());
            arg.erase(arg.begin() + k, arg.begin() + k + 3);
            break;
        }
    if (arg.size() != 3 && arg.size() != 4) { std::cerr << "usage: check_drawing BASE PAIRS A [COLOURS] [--change x y]\n"; return 2; }

    std::ifstream base(arg[0]), pairs(arg[1]);
    if (!(base >> n) || n < 1 || n > MAXN) fail("BASE cannot be read");
    edge.resize(n); inH.resize(n); from.resize(n); upto.resize(n);
    for (int x = 0; x < n; x++) {
        string row;
        if (!(base >> row) || (int)row.size() != n) fail("BASE has the wrong form");
        for (int y = 0; y < n; y++) {
            if (row[y] == '1') edge[x].add(y);
            else if (row[y] != '0') fail("BASE has the wrong form");
            (y < x ? upto : from)[x].add(y);
        }
        upto[x].add(x);
        all.add(x);
    }
    for (int x = 0; x < n; x++) for (int y = 0; y <= x; y++) if (edge[x].has(y) != edge[y].has(x) || edge[x].has(x)) fail("BASE is not symmetric");
    if (!pairs) fail("PAIRS cannot be read");
    for (int x, y; pairs >> x >> y;) {
        if (x < 0 || x >= y || y >= n) fail("PAIRS has the wrong form");
        inH[x].add(y); inH[y].add(x);
    }
    if (!pairs.eof()) fail("PAIRS has the wrong form");
    if (cx >= 0) {
        if (cx >= cy || cy >= n) fail("--change x y needs x < y < n");
        if (inH[cx].has(cy)) { inH[cx].remove(cy); inH[cy].remove(cx); } else { inH[cx].add(cy); inH[cy].add(cx); }
    }
    string colours;
    if (arg.size() == 4) {
        std::ifstream f(arg[3]);
        if (!(f >> colours) || (int)colours.size() != n) fail("COLOURS has the wrong form");
    }

    int a = atoi(arg[2].c_str());
    check_triangles_and_pentagrams();
    check_independence_number(a);
    check_h(colours);
    check_no_blue_nine_clique();
    printf("no clique with 9 points and no independent set with %d points: R(9,%d) >= %d\nCHECK: PASS\n", a + 7, a + 7, 36 * n + 1);
    return 0;
}
