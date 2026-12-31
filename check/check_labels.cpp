// Checks a colouring of K_n that consists of vertices of M(797) and of new vertices: it has no red clique with more than R
// vertices and no blue clique with more than B vertices.  Standard C++17, no libraries.
//
//   c++ -O3 -std=c++17 -o check_labels check/check_labels.cpp
//   ./check_labels graphs/r12_14_1788.txt graphs/r12_14_1788_labels.txt 11 13
//   ./check_labels graphs/r12_15_1884.txt graphs/r12_15_1884_labels.txt 11 14
//   ./check_labels graphs/r12_13_1706.txt graphs/r12_13_1706_labels.txt 11 12
//
// The colouring M = M(797) and the label files are explained in the first lines of check_1706.py.  The program shows:
//
//  1. The graph file agrees with the labels.  Two old vertices have the colour that they have in M; a copy has the colours of
//     its vertex of M towards all old vertices; allred and allblue vertices are joined to all old vertices in red, or in blue.
//     Edges between two new vertices are free, and are read from the file.
//  2. M has no monochromatic K_11, in the same way as in check_1706.py.
//  3. No red clique K is too large.  Let S be the set of its new vertices.  If S has an allblue vertex, then K = S; the largest
//     red clique of new vertices is computed.  Otherwise let D be the set of the vertices of M of which S has a copy, and w(D)
//     the size of the largest red clique of M in D.  The old vertices of K together with a red clique in D are a red clique of
//     M, so |K| <= 10 + |S| - w(D).  If a vertex is added to S, then |S| grows by 1 and w(D) by at most 1.  So it is enough to
//     look at the maximal red cliques S of new vertices that are not allblue.  They are all listed.
//  4. If the bound of step 3 is too large for some S, the size is computed exactly: for a subset D' of D the largest K has all
//     allred vertices of S, all copies in S of the vertices in D', and a largest red clique among the old vertices that are
//     joined in red to all of D'.
//  5. The same for blue, with the colours exchanged.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

[[noreturn]] void fail(const string &text) {
    printf("CHECK: FAIL - %s\n", text.c_str());
    exit(1);
}

// a set of numbers below 64 W
template <int W> struct Set {
    uint64_t w[W] = {};
    void add(int i) { w[i / 64] |= 1ull << i % 64; }
    void remove(int i) { w[i / 64] &= ~(1ull << i % 64); }
    bool empty() const {
        for (uint64_t x : w) if (x) return false;
        return true;
    }
    int size() const {
        int s = 0;
        for (uint64_t x : w) s += __builtin_popcountll(x);
        return s;
    }
    int first() const {                              // the set must not be empty
        int k = 0;
        while (!w[k]) k++;
        return 64 * k + __builtin_ctzll(w[k]);
    }
    int pop() { int i = first(); remove(i); return i; }
    Set operator&(const Set &o) const { Set r; for (int k = 0; k < W; k++) r.w[k] = w[k] & o.w[k]; return r; }
    Set operator|(const Set &o) const { Set r; for (int k = 0; k < W; k++) r.w[k] = w[k] | o.w[k]; return r; }
    Set without(const Set &o) const { Set r; for (int k = 0; k < W; k++) r.w[k] = w[k] & ~o.w[k]; return r; }
    bool operator==(const Set &o) const { return equal(w, w + W, o.w); }
};
typedef Set<30> Large;                               // vertices of the colouring, or of M
typedef Set<6> Small;                                // new vertices

// branch and bound with a greedy colouring
template <class S> void expand(const vector<S> &adj, S inside, int size, int &best) {
    vector<pair<int, int>> order;                    // vertices with the number of colours used so far
    S left = inside;
    for (int colours = 1; !left.empty(); colours++)
        for (S free = left; !free.empty();) {
            int v = free.pop();
            left.remove(v);
            free = free.without(adj[v]);
            order.push_back({v, colours});
        }
    for (size_t i = order.size(); i-- > 0;) {
        int v = order[i].first;
        if (size + order[i].second <= best) return;
        S rest = inside & adj[v];
        if (rest.empty()) best = max(best, size + 1);
        else expand(adj, rest, size + 1, best);
        inside.remove(v);
    }
}

// the size of the largest clique in the set `inside`
template <class S> int max_clique(const vector<S> &adj, const S &inside) {
    int best = 0;
    if (!inside.empty()) expand(adj, inside, 0, best);
    return best;
}

// ---------------------------------------------------------------- the colouring M
const int Q = 797, INF = Q, N_M = 2 * (Q + 1);
const char *NAME[2] = {"blue", "red"};
int chi[Q];

int point(int u) { return u < 2 * Q ? u % Q : INF; }
int sign(int u) { return u < Q || u == 2 * Q ? 1 : -1; }
int number(int x, int s) { return x == INF ? 2 * Q + (s == 1 ? 0 : 1) : x + (s == 1 ? 0 : Q); }

int red_m(int u, int v) {
    int x = point(u), y = point(v);
    if (x == y) return 0;
    int c = x == INF || y == INF ? 1 : chi[(x - y + Q) % Q];
    return sign(u) * sign(v) * c == 1;
}

int power(int x, int e) {
    long long r = 1, b = x;
    for (; e; e >>= 1, b = b * b % Q) if (e & 1) r = r * b % Q;
    return int(r);
}

Large orbit(int start, const vector<vector<int>> &perms) {
    Large seen;
    vector<int> todo{start};
    vector<char> done(N_M, 0);
    done[start] = 1;
    while (!todo.empty()) {
        int v = todo.back();
        todo.pop_back();
        seen.add(v);
        for (auto &p : perms) if (!done[p[v]]) { done[p[v]] = 1; todo.push_back(p[v]); }
    }
    return seen;
}

void check_base() {
    int g = 2;                                       // a primitive root; Q - 1 = 4 * 199
    while (power(g, (Q - 1) / 2) == 1 || power(g, (Q - 1) / 199) == 1) g++;
    vector<int> shift(N_M), scale(N_M), turn(N_M), swap(N_M);
    for (int u = 0; u < N_M; u++) {
        int x = point(u), s = sign(u);
        shift[u] = number(x == INF ? x : (x + 1) % Q, s);
        scale[u] = number(x == INF ? x : g * g % Q * x % Q, s);
        turn[u] = x == INF ? number(0, s) : x == 0 ? number(INF, s) : number(Q - power(x, Q - 2), s * chi[x]);
        swap[u] = number(x, -s);
    }
    for (auto *p : {&shift, &scale, &turn, &swap}) {
        vector<char> hit(N_M, 0);
        for (int v : *p) hit[v] = 1;
        if (count(hit.begin(), hit.end(), 1) != N_M) fail("not a permutation");
        for (int u = 0; u < N_M; u++) for (int v = 0; v < u; v++)
            if (red_m(u, v) != red_m((*p)[u], (*p)[v])) fail("a permutation does not keep the colours of M");
    }
    int a = number(INF, 1);
    if (orbit(a, {shift, turn, swap}).size() != N_M) fail("M: the permutations do not move every vertex to (oo, 1)");
    for (int c : {1, 0}) {
        vector<Large> adj(N_M);
        for (int u = 0; u < N_M; u++) for (int v = 0; v < N_M; v++) if (u != v && red_m(u, v) == c) adj[u].add(v);
        for (int x = 0; x <= Q; x++)
            if (!(adj[number(x, 1)] & adj[number(x, -1)]).empty()) fail("M: a clique with 3 vertices contains (x, 1) and (x, -1)");
        int s = c ? 1 : -1, first = number(0, s), second = number(c ? 1 : g, s);
        Large near = adj[a], both = adj[a] & adj[first];
        near.remove(number(INF, -1));
        if (shift[a] != a || scale[a] != a || scale[first] != first || !(orbit(first, {shift}) == near) ||
            !(orbit(second, {scale}) == both)) fail("M: the three vertices are not general");
        Large common = both & adj[second];
        int size = 3 + max_clique(adj, common);
        printf("M(797), %s: three vertices have %d common neighbours; largest clique of M: %d\n", NAME[c], common.size(), size);
        if (size > 10) fail("M has a monochromatic K_11");
    }
}

// ---------------------------------------------------------------- the colouring in the files
int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: check_labels GRAPH LABELS R B     (the largest red and the largest blue clique allowed)\n");
        return 2;
    }
    const int LIMIT[2] = {atoi(argv[4]), atoi(argv[3])};
    for (int x = 1; x < Q; x++) chi[x] = -1;
    for (int x = 1; x < Q; x++) chi[x * x % Q] = 1;

    vector<string> A;
    string line;
    for (ifstream f(argv[1]); getline(f, line);) A.push_back(line);
    const int n = int(A.size());
    if (n == 0 || n > 1920) fail("the graph file is missing, or the graph is too large for this program");
    for (auto &r : A) if (int(r.size()) != n || r.find_first_not_of("01") != string::npos) fail("not a square 0/1 matrix");
    for (int i = 0; i < n; i++) for (int j = 0; j <= i; j++)
        if (A[i][j] != A[j][i] || (i == j && A[i][i] != '0')) fail("the matrix is not symmetric with zero diagonal");
    auto red = [&](int i, int j) { return int(A[i][j] == '1'); };

    // 1. the labels
    vector<string> kind;
    vector<int> name;                                // the vertex of M, for old vertices and copies
    for (ifstream f(argv[2]); getline(f, line);) {
        istringstream words(line);
        string k, rest;
        int x = -1;
        words >> k;
        bool named = k == "old" || k == "copy";
        if (named && (!(words >> x) || x < 0 || x >= N_M)) fail("bad label: " + line);
        if ((!named && k != "allred" && k != "allblue") || words >> rest) fail("bad label: " + line);
        kind.push_back(k);
        name.push_back(x);
    }
    if (int(kind.size()) != n) fail("wrong number of labels");
    vector<int> old, fresh, removed, place(N_M, -1);
    vector<char> used(N_M, 0);
    for (int i = 0; i < n; i++) {
        (kind[i] == "old" ? old : fresh).push_back(i);
        if (kind[i] == "old" && used[name[i]]++) fail("a vertex of M occurs twice");
    }
    for (int x = 0; x < N_M; x++) if (!used[x]) { place[x] = int(removed.size()); removed.push_back(x); }
    const int m = int(fresh.size()), r = int(removed.size());
    if (m > 384 || r > 64) fail("too many new vertices, or too many removed ones, for this program");
    for (int i : fresh) if (kind[i] == "copy" && place[name[i]] < 0) fail("a copy of a vertex that is not removed");
    for (int i = 0; i < n; i++) for (int j : old) {
        if (i == j) continue;
        int want = kind[i] == "allred" ? 1 : kind[i] == "allblue" ? 0 : red_m(name[i], name[j]);
        if (red(i, j) != want) fail("vertex " + to_string(i) + " does not have the colours that its label says");
    }
    auto number_of = [&](const char *k) { return int(count(kind.begin(), kind.end(), k)); };
    printf("%d vertices: %d of M(797), %d copies of the %d others, %d allred, %d allblue; all labels agree with the file\n",
           n, int(old.size()), number_of("copy"), r, number_of("allred"), number_of("allblue"));

    // 2. the colouring M
    check_base();

    // 3. to 5. the cliques with new vertices
    for (int c : {1, 0}) {
        const int limit = LIMIT[c];
        const string other = c ? "allblue" : "allred";
        vector<Small> adj(m);
        Small everything, inside;
        for (int a = 0; a < m; a++) {
            everything.add(a);
            if (kind[fresh[a]] != other) inside.add(a);
            for (int b = 0; b < m; b++) if (a != b && red(fresh[a], fresh[b]) == c) adj[a].add(b);
        }
        auto too_large = [&] { fail(string("there is a ") + NAME[c] + " clique with " + to_string(limit + 1) + " vertices"); };
        const int top = max_clique(adj, everything);
        if (top > limit) too_large();

        // w(D): the largest clique of M in a set of removed vertices
        vector<uint64_t> inner(r, 0);
        for (int k = 0; k < r; k++) for (int l = 0; l < r; l++)
            if (k != l && red_m(removed[k], removed[l]) == c) inner[k] |= 1ull << l;
        unordered_map<uint64_t, int> known;
        function<int(uint64_t)> w = [&](uint64_t d) {
            if (!d) return 0;
            auto it = known.find(d);
            if (it != known.end()) return it->second;
            int k = __builtin_ctzll(d);
            int size = max(w(d & (d - 1)), 1 + w(d & inner[k]));
            return known[d] = size;
        };

        // the largest clique among the old vertices that are joined in colour c to all of D
        vector<Large> among(n), near(r);
        for (int i : old) for (int j : old) if (i != j && red(i, j) == c) among[i].add(j);
        for (int k = 0; k < r; k++) for (int j : old) if (red_m(removed[k], name[j]) == c) near[k].add(j);
        unordered_map<uint64_t, int> computed;
        auto old_clique = [&](uint64_t d) {
            auto it = computed.find(d);
            if (it != computed.end()) return it->second;
            Large common;
            for (int j : old) common.add(j);
            for (uint64_t e = d; e; e &= e - 1) common = common & near[__builtin_ctzll(e)];
            return computed[d] = max_clique(among, common);
        };

        // the largest clique whose new vertices are in the clique S: S has `constants` vertices that are not copies, and
        // copies[k] copies of removed vertex k.  If the result is at most `limit`, it may be only an upper bound.
        vector<int> copies(r, 0);
        int constants = 0;
        function<int(uint64_t)> largest = [&](uint64_t d) {
            int size = constants;
            for (uint64_t e = d; e; e &= e - 1) size += copies[__builtin_ctzll(e)];
            if (size + 10 - w(d) <= limit) return size + 10 - w(d);
            int best = size + old_clique(d);
            for (uint64_t e = d; e; e &= e - 1) best = max(best, largest(d & ~(e & -e)));
            return best;
        };

        // all maximal cliques S (Bron-Kerbosch with pivoting)
        long long cliques = 0, exact = 0;
        int worst = 0;
        vector<int> S;
        function<void(Small, Small)> list = [&](Small p, Small x) {
            if (p.empty()) {
                if (!x.empty()) return;
                uint64_t d = 0;
                for (int a : S) if (name[fresh[a]] >= 0) d |= 1ull << place[name[fresh[a]]];
                int size = int(S.size()) + 10 - w(d);
                cliques++;
                if (size > limit) {
                    exact++;
                    constants = 0;
                    fill(copies.begin(), copies.end(), 0);
                    for (int a : S) if (name[fresh[a]] >= 0) copies[place[name[fresh[a]]]]++; else constants++;
                    size = largest(d);
                    if (size > limit) too_large();
                }
                worst = max(worst, size);
                return;
            }
            int pivot = -1, most = -1;
            for (Small u = p | x; !u.empty();) {
                int v = u.pop(), k = (p & adj[v]).size();
                if (k > most) { most = k; pivot = v; }
            }
            for (Small u = p.without(adj[pivot]); !u.empty();) {
                int v = u.pop();
                S.push_back(v);
                list(p & adj[v], x & adj[v]);
                S.pop_back();
                p.remove(v);
                x.add(v);
            }
        };
        list(inside, Small());
        printf("%s: largest clique of new vertices %d; %lld maximal cliques without %s vertices, %lld of them need step 4; "
               "with old vertices at most %d\n", NAME[c], top, cliques, other.c_str(), exact, worst);
        fflush(stdout);
    }
    printf("CHECK: PASS - no red K_%d and no blue K_%d on %d vertices, so R(%d,%d) >= %d\n",
           LIMIT[1] + 1, LIMIT[0] + 1, n, LIMIT[1] + 1, LIMIT[0] + 1, n + 1);
}
