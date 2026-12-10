/* wowii_check.c -- brute-force invariants + WOWII conjecture evaluation.
 * Reads graph6 (n <= 14) from stdin. See README_c.md for the Lean mapping.
 * Usage: wowii_check [--dump] [--stream] < graphs.g6
 *   --stream: fflush(stdout) after every graph (for interactive drivers).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 14
#define MAXS (1 << MAXN)

typedef struct { long long p, q; } rat;

static long long gcdll(long long a, long long b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { long long t = a % b; a = b; b = t; } return a; }
static rat mkrat(long long p, long long q) { if (q < 0) { p = -p; q = -q; } long long g = gcdll(p, q); if (g == 0) g = 1; rat r = { p / g, q / g }; return r; }
static rat ri(long long p) { rat r = { p, 1 }; return r; }
static int ratcmp(rat a, rat b) { long long x = a.p * b.q, y = b.p * a.q; return (x > y) - (x < y); }
static rat ratsub(rat a, rat b) { return mkrat(a.p * b.q - b.p * a.q, a.q * b.q); }
static void ratstr(rat a, char *buf) { if (a.q == 1) sprintf(buf, "%lld", a.p); else sprintf(buf, "%lld/%lld", a.p, a.q); }

static int n, allm;
static uint32_t adj[MAXN], cadj[MAXN];
static uint8_t conn[MAXS], indep[MAXS], mis[MAXS], ecnt[MAXS], mm[MAXS];
static uint16_t one[MAXS], two[MAXS], ham[MAXS];
static uint8_t pcf[MAXS][MAXN], pcbest[MAXS];
static int dist[MAXN][MAXN];

#define NCONJ 15
static const char *cname[NCONJ] = { "c84", "c180", "c190", "c199", "c298", "c384b", "c389a", "c389af", "c389ac", "c392f", "c399c", "c402", "c418b", "c434d", "c434e" };
static long long cntH[NCONJ], cntV[NCONJ];
static int haveSlack[NCONJ];
static rat minSlack[NCONJ];
static char witness[NCONJ][64];

static int parse_g6(const char *s) {
    if (s[0] < 63 || s[0] > 126) return -1;
    n = s[0] - 63;
    if (n > MAXN) return -1;
    memset(adj, 0, sizeof adj);
    int k = 0; const char *p = s + 1;
    int bits = 0, cur = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bits == 0) { if (*p < 63 || *p > 126) return -1; cur = *p++ - 63; bits = 6; }
            bits--;
            if ((cur >> bits) & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
            k++;
        }
    return 0;
}

static inline int pc32(uint32_t x) { return __builtin_popcount(x); }
static inline int lowb(uint32_t x) { return __builtin_ctz(x); }

/* number of connected components of G[S] (S may be empty -> 0) */
static int ncomp(uint32_t S) {
    int c = 0;
    while (S) {
        uint32_t fr = S & -S, seen = fr;
        while (fr) { uint32_t nx = 0; for (uint32_t f = fr; f; f &= f - 1) nx |= adj[lowb(f)]; nx &= S & ~seen; seen |= nx; fr = nx; }
        S &= ~seen; c++;
    }
    return c;
}

static void process(const char *g6, int dump) {
    allm = (int)((1u << n) - 1);
    int N = 1 << n;
    int deg[MAXN], m = 0, dmin = 99, dmax = 0;
    for (int v = 0; v < n; v++) { cadj[v] = allm & ~adj[v] & ~(1u << v); deg[v] = pc32(adj[v]); m += deg[v]; if (deg[v] < dmin) dmin = deg[v]; if (deg[v] > dmax) dmax = deg[v]; }
    m /= 2;
    if (n == 0) dmin = 0;
    /* subset tables */
    conn[0] = 0; indep[0] = 1; mis[0] = 0; ecnt[0] = 0; mm[0] = 0; one[0] = 0; two[0] = 0; ham[0] = 0;
    for (int S = 1; S < N; S++) {
        int v = lowb(S); uint32_t R = S & ~(1u << v);
        ecnt[S] = ecnt[R] + pc32(adj[v] & R);
        indep[S] = indep[R] && !(adj[v] & R);
        int a = mis[R], b2 = 1 + mis[R & ~adj[v]]; mis[S] = a > b2 ? a : b2;
        int best = mm[R];
        for (uint32_t u = adj[v] & R; u; u &= u - 1) { int t = 1 + mm[R & ~(u & -u)]; if (t > best) best = t; }
        mm[S] = best;
        one[S] = one[R] | adj[v]; two[S] = two[R] | (one[R] & adj[v]);
        /* connectivity of G[S] */
        uint32_t fr = 1u << v, seen = fr;
        while (fr) { uint32_t nx = 0; for (uint32_t f = fr; f; f &= f - 1) nx |= adj[lowb(f)]; nx &= S & ~seen; seen |= nx; fr = nx; }
        conn[S] = (seen == (uint32_t)S);
        /* Hamiltonian path endpoints in G[S] */
        if (R == 0) ham[S] = S;
        else { uint32_t h = 0; for (uint32_t w = S; w; w &= w - 1) { int x = lowb(w); if (ham[S & ~(1u << x)] & adj[x]) h |= 1u << x; } ham[S] = h; }
    }
    int connected = n >= 1 && conn[allm];
    int alpha = mis[allm];
    /* distances (BFS); unreachable -> 0 as Mathlib dist */
    int ecc[MAXN];
    for (int s = 0; s < n; s++) {
        for (int t = 0; t < n; t++) dist[s][t] = 0;
        uint32_t seen = 1u << s, fr = seen; int d = 0; ecc[s] = 0;
        while (fr) { uint32_t nx = 0; for (uint32_t f = fr; f; f &= f - 1) nx |= adj[lowb(f)]; nx &= ~seen; seen |= nx; d++; for (uint32_t f = nx; f; f &= f - 1) dist[s][lowb(f)] = d; if (nx) ecc[s] = d; fr = nx; }
    }
    int rad = 99, diam = 0;
    for (int v = 0; v < n; v++) { if (ecc[v] < rad) rad = ecc[v]; if (ecc[v] > diam) diam = ecc[v]; }
    if (n == 0) rad = 0;
    int mde = 0;
    for (int v = 0; v < n; v++) { int c = 0; for (int w = 0; w < n; w++) if (dist[v][w] % 2 == 0) c++; if (c > mde) mde = c; }
    /* dominations, tree, Ls, kappa, swc, b */
    int gt = 0, g2 = n, idom = 0, tree = 0, gc = 99, kappa = 99, swc = 0, bb = 0;
    int gtf = 99, idf = 99;
    for (int S = 1; S < N; S++) {
        int c = pc32(S);
        if (one[S] == allm && c < gtf) gtf = c;
        if ((~S & allm & ~two[S]) == 0 && c < g2) g2 = c;
        if (indep[S] && ((one[S] | S) == allm) && c < idf) idf = c;
        if (conn[S] && ecnt[S] == c - 1 && c > tree) tree = c;
        if (conn[S] && ((one[S] | S) == allm) && c < gc) gc = c;
        if (!conn[allm & ~S] && c < kappa) kappa = c;
        int md = 99; for (uint32_t w = S; w; w &= w - 1) { int t = pc32(cadj[lowb(w)] & S); if (t < md) md = t; }
        if (md > swc) swc = md;
        if (indep[S]) { int t = c + mis[allm & ~S]; if (t > bb) bb = t; }
    }
    if (n >= 1 && !conn[0]) { /* S = empty: complement = V */ if (!conn[allm]) kappa = 0; }
    if (n <= 1) kappa = 0; else if (kappa > n - 1) kappa = n - 1;
    gt = gtf == 99 ? 0 : gtf; /* sInf empty = 0 */
    idom = idf == 99 ? 0 : idf;
    if (n >= 1 && (allm & ~two[0]) == 0) g2 = 0;
    if (n == 0) g2 = 0;
    if (n <= 1) bb = n;
    int Ls;
    if (!connected) Ls = 0; /* only used under connectivity hypothesis */
    else if (n == 1) Ls = 0; else if (n == 2) Ls = 2; else Ls = n - gc;
    int hp = (n == 0) ? 0 : (ham[allm] != 0);
    /* path cover number */
    int pc;
    if (n == 0) pc = 0;
    else if (hp) pc = 1;
    else {
        for (int S = 1; S < N; S++) {
            int v0 = lowb(S); uint32_t R0 = S & ~(1u << v0);
            int best = 99;
            if (R0 == 0) { pcf[S][v0] = 1; pcbest[S] = 1; continue; }
            for (uint32_t w = S; w; w &= w - 1) {
                int v = lowb(w); uint32_t R = S & ~(1u << v);
                int f = pcbest[R] + 1;
                for (uint32_t u = adj[v] & R; u; u &= u - 1) { int t = pcf[R][lowb(u)]; if (t < f) f = t; }
                pcf[S][v] = f; if (f < best) best = f;
            }
            pcbest[S] = best;
        }
        pc = pcbest[allm];
    }
    /* degree sequence */
    int ds[MAXN];
    for (int v = 0; v < n; v++) ds[v] = deg[v];
    for (int i = 1; i < n; i++) { int x = ds[i], j = i; while (j > 0 && ds[j - 1] > x) { ds[j] = ds[j - 1]; j--; } ds[j] = x; }
#define GETD(i) ((i) < n ? ds[(i)] : 0)
    int d2nd = GETD(1);
    int annih = 0; { int s = 0; for (int k = 0; k < n; k++) { s += ds[k]; if (s <= m) annih = k + 1; else break; } }
    int mult = 0; for (int i = 0; i < n; i++) { int c = 0; for (int j = 0; j < n; j++) if (ds[j] == ds[i]) c++; if (c > mult) mult = c; }
    int mu = mm[allm];

    /* conjectures */
    int H[NCONJ]; rat L[NCONJ], Rr[NCONJ];
    for (int i = 0; i < NCONJ; i++) { H[i] = 0; L[i] = ri(0); Rr[i] = ri(0); }
    int nt = n >= 2;
    /* 84 */
    if (connected && nt && dmin > 0) { H[0] = 1; L[0] = mkrat(2LL * rad, dmin); Rr[0] = ri(tree); }
    /* 180 */
    if (connected && nt) { H[1] = 1; L[1] = ri(1 + alpha + mde); Rr[1] = ri(Ls + bb); }
    /* 190: (Ls+1)/2 <= sigma over R */
    if (connected && nt && Ls + 1 <= 2 * d2nd) { H[2] = 1; L[2] = ri(1); Rr[2] = ri(hp); }
    /* 199: tree - 2 (truncated) <= kappa */
    if (connected && nt && (tree > 2 ? tree - 2 : 0) <= kappa) { H[3] = 1; L[3] = ri(1); Rr[3] = ri(hp); }
    if (connected && n > 2) {
        /* 298 */
        int c4 = 0;
        for (int a = 0; a < n && !c4; a++) for (int c = a + 1; c < n; c++) if (pc32(adj[a] & adj[c]) >= 2) { c4 = 1; break; }
        H[4] = 1; L[4] = ri(gt); Rr[4] = ri(annih + (c4 ? 0 : 1));
        /* 384b */
        int tcard = 0; { /* tri counts can exceed 31: use array */ int seenT[200] = { 0 }; for (int v = 0; v < n; v++) if (!seenT[ecnt[adj[v]]]) { seenT[ecnt[adj[v]]] = 1; tcard++; } }
        H[5] = 1; L[5] = ri(g2); Rr[5] = ri(n - (tcard + 1) / 2);
        int A2le = 0; for (int v = 0; v < n; v++) if (deg[v] <= 2) A2le++;
        /* 389a */
        if (n % 4 == 0) { int k = n / 4; int idx = k >= 1 ? k - 1 : 0; H[6] = 1; L[6] = ri(g2); Rr[6] = ri((long long)mult * (GETD(idx) + A2le) - 1); }
        { int k = n / 4; if (k < 1) k = 1; int idx = k - 1; H[7] = 1; L[7] = ri(g2); Rr[7] = ri((long long)mult * (GETD(idx) + A2le) - 1); }
        { int k = (n + 3) / 4; int idx = k >= 1 ? k - 1 : 0; H[8] = 1; L[8] = ri(g2); Rr[8] = ri((long long)mult * (GETD(idx) + A2le) - 1); }
        /* 392f */
        uint32_t Ad = 0, A2 = 0, AD = 0;
        for (int v = 0; v < n; v++) { if (deg[v] == dmin) Ad |= 1u << v; if (deg[v] == 2) A2 |= 1u << v; if (deg[v] == dmax) AD |= 1u << v; }
        uint32_t NA2 = 0, NAd = 0;
        for (int v = 0; v < n; v++) { if (A2 >> v & 1) NA2 |= adj[v]; if (Ad >> v & 1) NAd |= adj[v]; }
        int X = 0; for (int v = 0; v < n; v++) if (pc32(adj[v] & NAd) == 1) X++;
        H[9] = 1; L[9] = ri(g2); Rr[9] = ri(mu + mm[NA2] + X);
        /* 399c */
        int WP = 0; for (int k = 1; k <= n; k++) if (k + GETD(k - 1) <= n) WP = k;
        int minI = 99; for (int v = 0; v < n; v++) if (mis[adj[v]] < minI) minI = mis[adj[v]];
        int Mc = 0; for (int v = 0; v < n; v++) if (mis[adj[v]] == minI) Mc++;
        H[10] = 1; L[10] = ri(g2); Rr[10] = mkrat(2LL * WP + 6LL * Mc, 3);
        /* 402 */
        int iso = 0; for (int v = 0; v < n; v++) if ((Ad >> v & 1) && !(adj[v] & Ad)) iso++;
        int oneD = 0; for (int v = 0; v < n; v++) if (pc32(adj[v] & AD) == 1) oneD++;
        H[11] = 1; L[11] = ri(g2); Rr[11] = ri(2LL * (iso + oneD + gt));
        if (n > 3) {
            /* 418b: A = min-degree vertices; N(A) open nbhd */
            H[12] = 1; L[12] = ri(idom); Rr[12] = ri(mis[allm & ~Ad] + (long long)ecnt[NAd] * pc);
            /* 434d */
            uint32_t B = 0; for (int v = 0; v < n; v++) if (ecc[v] == diam) B |= 1u << v;
            uint32_t NB = B; for (int v = 0; v < n; v++) if (B >> v & 1) NB |= adj[v];
            H[13] = 1; L[13] = ri(idom); Rr[13] = ri((long long)swc - ncomp(NB) + 2);
            /* 434e */
            uint32_t C = 0; for (int v = 0; v < n; v++) if (ecc[v] == rad) C |= 1u << v;
            int eC = 0; for (int v = 0; v < n; v++) if (!(C >> v & 1)) { int dm = 99; for (int c = 0; c < n; c++) if ((C >> c & 1) && dist[v][c] < dm) dm = dist[v][c]; if (dm > eC) eC = dm; }
            H[14] = 1; L[14] = ri(idom); Rr[14] = ri((long long)swc - eC + 2);
        }
    }
    char line[2048]; int pos = 0;
    pos += sprintf(line + pos, "%s n=%d m=%d dmin=%d dmax=%d alpha=%d rad=%d Ls=%d b=%d tree=%d kappa=%d hp=%d d2nd=%d annih=%d gt=%d g2=%d idom=%d mu=%d pc=%d swc=%d mde=%d",
                   g6, n, m, dmin, dmax, alpha, rad, Ls, bb, tree, kappa, hp, d2nd, annih, gt, g2, idom, mu, pc, swc, mde);
    int viol[NCONJ];
    for (int i = 0; i < NCONJ; i++) {
        viol[i] = 0;
        if (!H[i]) { pos += sprintf(line + pos, " %s=0:-:-", cname[i]); continue; }
        char a[64], b[64]; ratstr(L[i], a); ratstr(Rr[i], b);
        pos += sprintf(line + pos, " %s=1:%s:%s", cname[i], a, b);
        cntH[i]++;
        if (ratcmp(L[i], Rr[i]) > 0) { viol[i] = 1; cntV[i]++; }
        rat sl = ratsub(Rr[i], L[i]);
        if (!haveSlack[i] || ratcmp(sl, minSlack[i]) < 0) { haveSlack[i] = 1; minSlack[i] = sl; snprintf(witness[i], sizeof witness[i], "%s", g6); }
    }
    if (dump) puts(line);
    else for (int i = 0; i < NCONJ; i++) if (viol[i]) printf("VIOL %s %s\n", cname[i], line);
}

int main(int argc, char **argv) {
    int dump = 0, stream = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--dump")) dump = 1;
        else if (!strcmp(argv[i], "--stream")) stream = 1;
    }
    char buf[256]; long long ng = 0;
    while (fgets(buf, sizeof buf, stdin)) {
        char *s = buf;
        if (!strncmp(s, ">>graph6<<", 10)) s += 10;
        size_t l = strlen(s); while (l && (s[l - 1] == '\n' || s[l - 1] == '\r' || s[l - 1] == ' ')) s[--l] = 0;
        if (!l) continue;
        if (parse_g6(s)) { fprintf(stderr, "bad graph6 or n>%d: %s\n", MAXN, s); return 2; }
        ng++;
        process(s, dump);
        if (stream) fflush(stdout);
    }
    fprintf(stderr, "graphs read: %lld\n", ng);
    for (int i = 0; i < NCONJ; i++) {
        char sb[64] = "-";
        if (haveSlack[i]) ratstr(minSlack[i], sb);
        fprintf(stderr, "%-7s H=%lld viol=%lld minslack=%s witness=%s\n", cname[i], cntH[i], cntV[i], sb, haveSlack[i] ? witness[i] : "-");
    }
    return 0;
}
