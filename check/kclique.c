/* Count the monochromatic cliques of a given size in a red/blue coloured complete graph, by exhaustion.
 * No structure of the graph is used.
 *
 * usage: kclique GRAPH COLOUR K [X Y]
 *   GRAPH   n lines of n characters; character j of line i is 1 if the edge ij is red, 0 if it is blue
 *   COLOUR  1 (red) or 0 (blue)
 *   K       the size of the cliques to count (2 or more)
 *   X Y     optional control: recolour the pair XY to COLOUR first, and count only the cliques that contain it
 *
 * Every clique is counted once, by its vertices in decreasing order.  A branch is cut only when fewer
 * candidates are left than vertices are still needed.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 1472
#define W (MAXN / 64)
typedef struct { uint64_t w[W]; } set;

static int n, words;
static char M[MAXN + 1][MAXN + 2];
static set A[MAXN];
static uint64_t nodes;

static uint64_t count(set *c, int need) {
    uint64_t total = 0;
    nodes++;
    if (need == 1) {
        for (int i = 0; i < words; i++) total += __builtin_popcountll(c->w[i]);
        return total;
    }
    for (int i = words - 1; i >= 0; i--)
        while (c->w[i]) {
            int b = 63 - __builtin_clzll(c->w[i]), k = 0;
            const set *a = &A[i * 64 + b];
            set d;
            c->w[i] &= ~(1ULL << b);
            for (int j = 0; j < words; j++) {
                d.w[j] = j <= i ? c->w[j] & a->w[j] : 0;
                k += __builtin_popcountll(d.w[j]);
            }
            if (k >= need - 1) total += count(&d, need - 1);
        }
    return total;
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 6) { fprintf(stderr, "usage: kclique GRAPH COLOUR K [X Y]\n"); return 2; }
    char colour = argv[2][0];
    int k = atoi(argv[3]), x = -1, y = -1;
    long edges = 0;
    uint64_t total;
    FILE *f = fopen(argv[1], "r");
    if (!f || (colour != '0' && colour != '1') || k < 2) { fprintf(stderr, "bad arguments\n"); return 2; }
    while (n <= MAXN && fgets(M[n], MAXN + 2, f)) {
        M[n][strcspn(M[n], "\r\n")] = 0;
        if (M[n][0]) n++;
    }
    fclose(f);
    if (n > MAXN) { fprintf(stderr, "more than %d vertices\n", MAXN); return 2; }
    words = (n + 63) / 64;
    for (int i = 0; i < n; i++) {
        if ((int)strlen(M[i]) != n || (int)strspn(M[i], "01") != n) { fprintf(stderr, "line %d is not %d characters 0/1\n", i, n); return 2; }
        for (int j = 0; j < i; j++) if (M[i][j] != M[j][i]) { fprintf(stderr, "not symmetric at %d %d\n", i, j); return 2; }
        if (M[i][i] != '0') { fprintf(stderr, "loop at %d\n", i); return 2; }
    }
    if (argc == 6) {
        x = atoi(argv[4]); y = atoi(argv[5]);
        if (x < 0 || y < 0 || x >= n || y >= n || x == y || M[x][y] == colour) { fprintf(stderr, "the pair must have the other colour\n"); return 2; }
        M[x][y] = M[y][x] = colour;
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (i != j && M[i][j] == colour) { A[i].w[j / 64] |= 1ULL << (j % 64); edges += i < j; }
    set all;
    memset(&all, 0, sizeof all);
    if (x < 0) {
        for (int i = 0; i < n; i++) all.w[i / 64] |= 1ULL << (i % 64);
        total = count(&all, k);
    } else {
        for (int j = 0; j < words; j++) all.w[j] = A[x].w[j] & A[y].w[j];
        total = k == 2 ? 1 : count(&all, k - 2);
    }
    printf("n = %d, %s edges %ld%s: %llu cliques K_%d (%llu nodes)\n", n, colour == '1' ? "red" : "blue", edges,
           x < 0 ? "" : ", one pair recoloured", (unsigned long long)total, k, (unsigned long long)nodes);
    return 0;
}
