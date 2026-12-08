/* Route B, C port of dim4_backtrack.py (same search order, same node definition).
 * Used only to measure L0/L1, which are too slow in pure Python.
 * Node counts are cross-checked against the Python reference at L2+/L2/L2b
 * (see NOTES.md).  Build: cc -O2 -o dim4_backtrack dim4_backtrack.c
 * Usage: ./dim4_backtrack BOUND LEVEL [MAXSOL]   LEVEL in L0 L1 L2b L2 L2+
 * MAXSOL = 0 means count all solutions.
 * Optional 4th arg F0: with LEVEL L0, run only the subtree F(0)=F0 (for parallel L0 runs;
 * the 16 subtrees partition the L0 tree, so L0 nodes = 1 + sum of subtree nodes - 16 roots... see NOTES).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 16
static int F[N], used[N], cnt[N][N], cap, fixedv[N];
static int restrict_k = -1, restrict_mask = 0;
static unsigned long long nodes, sols, maxsol, depth_nodes[N + 1];
static int first[N], have_first;

static int rec(int k) {
    nodes++;
    depth_nodes[k]++;
    if (k == N) {
        sols++;
        if (!have_first) { memcpy(first, F, sizeof F); have_first = 1; }
        return maxsol && sols >= maxsol;
    }
    for (int v = 0; v < N; v++) {
        if (fixedv[k] >= 0 && v != fixedv[k]) continue;
        if (k == restrict_k && !((restrict_mask >> v) & 1)) continue;
        if (used[v]) continue;
        int ok = 1;
        for (int j = 0; j < k; j++)
            if (cnt[j ^ k][F[j] ^ v] >= cap) { ok = 0; break; }
        if (!ok) continue;
        for (int j = 0; j < k; j++) cnt[j ^ k][F[j] ^ v]++;
        used[v] = 1; F[k] = v;
        int stop = rec(k + 1);
        used[v] = 0; F[k] = -1;
        for (int j = 0; j < k; j++) cnt[j ^ k][F[j] ^ v]--;
        if (stop) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s BOUND LEVEL [MAXSOL]\n", argv[0]); return 2; }
    int bound = atoi(argv[1]);
    const char *lv = argv[2];
    maxsol = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
    cap = bound / 2;
    for (int i = 0; i < N; i++) { fixedv[i] = -1; F[i] = -1; }
    if (strcmp(lv, "L0")) fixedv[0] = 0;
    else if (argc > 4) fixedv[0] = atoi(argv[4]);
    if (!strcmp(lv, "L2b") || !strcmp(lv, "L2") || !strcmp(lv, "L2+")) { fixedv[1] = 1; fixedv[2] = 2; }
    if (!strcmp(lv, "L2") || !strcmp(lv, "L2+")) {
        if (bound > 2) { fprintf(stderr, "L2/L2+ need bound 2\n"); return 2; }
        fixedv[3] = 4;
    }
    if (!strcmp(lv, "L2+")) { restrict_k = 4; restrict_mask = (1<<3)|(1<<5)|(1<<6)|(1<<7)|(1<<8); }
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    rec(0);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double s = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("{\"n\": 4, \"bound\": %d, \"level\": \"%s\", \"nodes\": %llu, \"solutions\": %llu, "
           "\"complete\": %s, \"seconds\": %.3f, \"nodes_per_depth\": [",
           bound, lv, nodes, sols, (maxsol && sols >= maxsol) ? "false" : "true", s);
    for (int i = 0; i <= N; i++) printf("%llu%s", depth_nodes[i], i < N ? ", " : "");
    printf("], \"first_solution\": ");
    if (have_first) { printf("\""); for (int i = 0; i < N; i++) printf("%x", first[i]); printf("\""); }
    else printf("null");
    printf("}\n");
    return 0;
}
