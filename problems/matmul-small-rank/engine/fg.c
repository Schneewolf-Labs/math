/*
 * fg: native flip-graph search for matrix multiplication schemes over F2.
 *
 * C11, libc only.  See README.md in this directory for the design, the move
 * set with citations, the CLI contract and measured performance.
 *
 *   [KM]  M. Kauers, J. Moosbauer, "Flip graphs for matrix multiplication",
 *         arXiv:2212.01175 (2022).  Flips (Def. 4), reductions (Def. 2 and
 *         Prop. 3), random walk (Alg. 1).
 *   [AIH] Y. Arai, Y. Ichikawa, K. Hukushima, "Adaptive flip graph algorithm
 *         for matrix multiplication", arXiv:2312.16960 (2024).  Plus
 *         transition (Def. 4.1).
 *
 * Representation.  A scheme is a list of rank-one tensors u (x) v (x) w over
 * F2.  Each factor is one uint64 bitmask with the same packing as
 * scripts/scheme_io.py and SchneewolfMath/MatMul.lean:
 *     U bit i*m+k (n x m),  V bit k*p+j (m x p),  W bit i*p+j (n x p).
 * W is indexed like C (NOT transposed).  The scheme is correct iff for all
 * i,i' < n; k,k' < m; j,j' < p
 *     sum_t U_t[i][k] V_t[k'][j] W_t[i'][j'] = [k=k' and i=i' and j=j']  (mod 2).
 *
 * For every position (0 = U, 1 = V, 2 = W) a hash map sends a factor value
 * to a bucket holding the indices of the terms carrying that factor.  Buckets
 * with >= 2 members are kept in an "active" list, so a random flip is drawn
 * in O(1) without rejection: pick an active bucket uniformly, then an ordered
 * pair of distinct members uniformly.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define FG_VERSION "fg 1.0 (engine/fg.c)"

/* ------------------------------------------------------------------ PRNG */
/* xoshiro256** (Blackman & Vigna), seeded with splitmix64. */
typedef struct { uint64_t s[4]; } rng_t;

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(rng_t *r) {
    uint64_t *s = r->s;
    uint64_t res = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
    s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
    s[2] ^= t; s[3] = rotl(s[3], 45);
    return res;
}
/* uniform in [0, n), n >= 1 (Lemire's multiply-shift; bias < n/2^64, negligible) */
static inline uint32_t rng_below(rng_t *r, uint32_t n) {
    return (uint32_t)(((rng_next(r) >> 32) * (uint64_t)n) >> 32);
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ---------------------------------------------------------------- format */
typedef struct {
    int n, m, p;
    int NM, MP, NP;              /* bit widths of U, V, W */
    uint64_t mask[3];            /* valid bits per position */
    uint64_t *target;            /* NM*MP words, word a*MP+b = W-bits of the mm tensor */
} format_t;

static uint64_t lowmask(int bits) { return bits >= 64 ? ~0ULL : ((1ULL << bits) - 1); }

static void format_init(format_t *F, int n, int m, int p) {
    F->n = n; F->m = m; F->p = p;
    F->NM = n * m; F->MP = m * p; F->NP = n * p;
    F->mask[0] = lowmask(F->NM); F->mask[1] = lowmask(F->MP); F->mask[2] = lowmask(F->NP);
    F->target = calloc((size_t)F->NM * F->MP, sizeof(uint64_t));
    /* Built from the Brent right-hand side [k=k' & i=i' & j=j'], not from the
       standard scheme. */
    for (int i = 0; i < n; i++) for (int k = 0; k < m; k++)
    for (int k2 = 0; k2 < m; k2++) for (int j = 0; j < p; j++)
    for (int i2 = 0; i2 < n; i2++) for (int j2 = 0; j2 < p; j2++)
        if (k == k2 && i == i2 && j == j2)
            F->target[(i * m + k) * F->MP + (k2 * p + j)] |= 1ULL << (i2 * p + j2);
}

/* ---------------------------------------------------------------- scheme */
typedef struct {
    uint64_t key;
    int cnt, act, pos, live;
    int *mem;                    /* member term indices, capacity = cap */
} bucket_t;

typedef struct {
    const format_t *F;
    int cap;                     /* max number of terms */
    int R;                       /* current rank */
    uint64_t *f[3];              /* factors */
    int *bid[3];                 /* bucket id of term t at position pos */
    int *slot[3];                /* index of t in that bucket's member list */
    /* buckets */
    int nbk;
    bucket_t *bk;
    int *bfree, nfree;
    int *memblock;
    /* hash tables (linear probing, backward-shift deletion), entries are bucket ids */
    int hbits;
    uint32_t hmask;
    int *ht[3];
    /* active buckets (cnt >= 2) */
    int *act, nact;
    /* dirty bucket ids awaiting a reduction check */
    int *dirty, ndirty, dcap;
    /* statistics */
    uint64_t flips, reductions, plus, zero_drops;
} scheme_t;

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(3); }
    return p;
}

static void scheme_alloc(scheme_t *S, const format_t *F, int cap) {
    memset(S, 0, sizeof *S);
    S->F = F; S->cap = cap;
    for (int q = 0; q < 3; q++) {
        S->f[q] = xmalloc(sizeof(uint64_t) * cap);
        S->bid[q] = xmalloc(sizeof(int) * cap);
        S->slot[q] = xmalloc(sizeof(int) * cap);
    }
    S->nbk = 3 * cap + 8;
    S->bk = xmalloc(sizeof(bucket_t) * S->nbk);
    S->bfree = xmalloc(sizeof(int) * S->nbk);
    S->memblock = xmalloc(sizeof(int) * (size_t)S->nbk * cap);
    for (int b = 0; b < S->nbk; b++) S->bk[b].mem = S->memblock + (size_t)b * cap;
    int hb = 4;
    while ((1 << hb) < 4 * cap) hb++;
    S->hbits = hb; S->hmask = (1u << hb) - 1;
    for (int q = 0; q < 3; q++) S->ht[q] = xmalloc(sizeof(int) << hb);
    S->act = xmalloc(sizeof(int) * S->nbk);
    S->dcap = 64 * cap + 64;
    S->dirty = xmalloc(sizeof(int) * S->dcap);
}

static void scheme_free(scheme_t *S) {
    for (int q = 0; q < 3; q++) { free(S->f[q]); free(S->bid[q]); free(S->slot[q]); free(S->ht[q]); }
    free(S->bk); free(S->bfree); free(S->memblock); free(S->act); free(S->dirty);
}

static void scheme_clear(scheme_t *S) {
    S->R = 0;
    S->nfree = 0;
    for (int b = S->nbk - 1; b >= 0; b--) { S->bk[b].live = 0; S->bfree[S->nfree++] = b; }
    for (int q = 0; q < 3; q++) memset(S->ht[q], -1, sizeof(int) << S->hbits);
    S->nact = 0; S->ndirty = 0;
}

static inline uint32_t hslot(const scheme_t *S, uint64_t key) {
    return (uint32_t)((key * 0x9E3779B97F4A7C15ULL) >> (64 - S->hbits));
}

static int bucket_find(const scheme_t *S, int pos, uint64_t key) {
    const int *ht = S->ht[pos];
    for (uint32_t h = hslot(S, key);; h = (h + 1) & S->hmask) {
        int b = ht[h];
        if (b < 0) return -1;
        if (S->bk[b].key == key) return b;
    }
}

static int bucket_get(scheme_t *S, int pos, uint64_t key) {
    int *ht = S->ht[pos];
    uint32_t h = hslot(S, key);
    for (;; h = (h + 1) & S->hmask) {
        int b = ht[h];
        if (b < 0) break;
        if (S->bk[b].key == key) return b;
    }
    int b = S->bfree[--S->nfree];
    bucket_t *B = &S->bk[b];
    B->key = key; B->cnt = 0; B->act = -1; B->pos = pos; B->live = 1;
    ht[h] = b;
    return b;
}

static void bucket_delete(scheme_t *S, int b) {
    bucket_t *B = &S->bk[b];
    int *ht = S->ht[B->pos];
    uint32_t h = hslot(S, B->key);
    while (ht[h] != b) h = (h + 1) & S->hmask;
    /* backward-shift deletion */
    uint32_t i = h;
    for (;;) {
        ht[i] = -1;
        uint32_t j = i;
        for (;;) {
            j = (j + 1) & S->hmask;
            if (ht[j] < 0) goto done;
            uint32_t home = hslot(S, S->bk[ht[j]].key);
            /* can ht[j] move to i?  yes iff home is not in (i, j] cyclically */
            if (((j - home) & S->hmask) >= ((j - i) & S->hmask)) break;
        }
        ht[i] = ht[j];
        i = j;
    }
done:
    B->live = 0;
    S->bfree[S->nfree++] = b;
}

static inline void mark_dirty(scheme_t *S, int b) {
    if (S->ndirty < S->dcap) S->dirty[S->ndirty++] = b;
}

static void attach(scheme_t *S, int t, int pos) {
    int b = bucket_get(S, pos, S->f[pos][t]);
    bucket_t *B = &S->bk[b];
    S->bid[pos][t] = b;
    S->slot[pos][t] = B->cnt;
    B->mem[B->cnt++] = t;
    if (B->cnt == 2) { B->act = S->nact; S->act[S->nact++] = b; }
}

static void detach(scheme_t *S, int t, int pos) {
    int b = S->bid[pos][t];
    bucket_t *B = &S->bk[b];
    int k = S->slot[pos][t];
    int last = B->mem[--B->cnt];
    B->mem[k] = last;
    S->slot[pos][last] = k;
    if (B->cnt == 1) {
        int a = B->act, ob = S->act[--S->nact];
        S->act[a] = ob; S->bk[ob].act = a; B->act = -1;
    } else if (B->cnt == 0) {
        bucket_delete(S, b);
    }
}

static inline void set_factor(scheme_t *S, int t, int pos, uint64_t val) {
    detach(S, t, pos);
    S->f[pos][t] = val;
    attach(S, t, pos);
}

static int add_term(scheme_t *S, uint64_t u, uint64_t v, uint64_t w) {
    if (S->R >= S->cap) { fprintf(stderr, "internal error: term capacity exceeded\n"); exit(3); }
    int t = S->R++;
    S->f[0][t] = u; S->f[1][t] = v; S->f[2][t] = w;
    for (int q = 0; q < 3; q++) attach(S, t, q);
    return t;
}

/* remove term i; the last term moves into slot i */
static void remove_term(scheme_t *S, int i) {
    int last = S->R - 1;
    for (int q = 0; q < 3; q++) detach(S, i, q);
    if (i != last) {
        for (int q = 0; q < 3; q++) {
            S->f[q][i] = S->f[q][last];
            int b = S->bid[q][last], k = S->slot[q][last];
            S->bid[q][i] = b; S->slot[q][i] = k;
            S->bk[b].mem[k] = i;
        }
    }
    S->R--;
}

/* remove a set of distinct term indices (sorted descending so swaps are safe) */
static void remove_terms(scheme_t *S, int *idx, int k) {
    for (int a = 1; a < k; a++) {          /* insertion sort, descending */
        int x = idx[a], b = a - 1;
        while (b >= 0 && idx[b] < x) { idx[b + 1] = idx[b]; b--; }
        idx[b + 1] = x;
    }
    for (int a = 0; a < k; a++)
        if (a == 0 || idx[a] != idx[a - 1]) remove_term(S, idx[a]);
}

static void scheme_load(scheme_t *S, const uint64_t *u, const uint64_t *v, const uint64_t *w, int R) {
    scheme_clear(S);
    for (int t = 0; t < R; t++) add_term(S, u[t], v[t], w[t]);
    S->ndirty = 0;
}

static void standard_scheme(const format_t *F, uint64_t *u, uint64_t *v, uint64_t *w) {
    int t = 0;
    for (int i = 0; i < F->n; i++) for (int k = 0; k < F->m; k++) for (int j = 0; j < F->p; j++) {
        u[t] = 1ULL << (i * F->m + k);
        v[t] = 1ULL << (k * F->p + j);
        w[t] = 1ULL << (i * F->p + j);
        t++;
    }
}

/* ------------------------------------------------------------- checkers */
/* Checker 1 (the invariant): the full tensor sum_t u(x)v(x)w, packed as
   NM*MP words of W-bits, compared with the target built from the Brent RHS.
   Also rejects zero factors and bits outside the format. Returns 1 if OK. */
static int tensor_ok(const format_t *F, const uint64_t *u, const uint64_t *v, const uint64_t *w, int R) {
    size_t nw = (size_t)F->NM * F->MP;
    uint64_t *T = calloc(nw, sizeof(uint64_t));
    int ok = 1;
    for (int t = 0; t < R && ok; t++) {
        if (!u[t] || !v[t] || !w[t]) ok = 0;
        if ((u[t] & ~F->mask[0]) || (v[t] & ~F->mask[1]) || (w[t] & ~F->mask[2])) ok = 0;
        for (uint64_t a = u[t]; a; a &= a - 1) {
            uint64_t *row = T + (size_t)__builtin_ctzll(a) * F->MP;
            for (uint64_t b = v[t]; b; b &= b - 1) row[__builtin_ctzll(b)] ^= w[t];
        }
    }
    if (ok) ok = memcmp(T, F->target, nw * sizeof(uint64_t)) == 0;
    free(T);
    return ok;
}

/* Checker 2 (independent, naive): unpack to 0/1 matrices exactly as the JSON
   writer does and evaluate every Brent equation by a sum over terms.  Returns
   the number of failing equations. */
static long brent_failures_naive(const format_t *F, const uint64_t *u, const uint64_t *v, const uint64_t *w, int R) {
    int n = F->n, m = F->m, p = F->p;
    unsigned char *U = calloc((size_t)R * n * m + 1, 1), *V = calloc((size_t)R * m * p + 1, 1),
                  *W = calloc((size_t)R * n * p + 1, 1);
    for (int t = 0; t < R; t++) {
        for (int i = 0; i < n; i++) for (int k = 0; k < m; k++) U[(t * n + i) * m + k] = (u[t] >> (i * m + k)) & 1;
        for (int k = 0; k < m; k++) for (int j = 0; j < p; j++) V[(t * m + k) * p + j] = (v[t] >> (k * p + j)) & 1;
        for (int i = 0; i < n; i++) for (int j = 0; j < p; j++) W[(t * n + i) * p + j] = (w[t] >> (i * p + j)) & 1;
    }
    long bad = 0;
    for (int i = 0; i < n; i++) for (int k = 0; k < m; k++) for (int k2 = 0; k2 < m; k2++)
    for (int j = 0; j < p; j++) for (int i2 = 0; i2 < n; i2++) for (int j2 = 0; j2 < p; j2++) {
        int lhs = 0;
        for (int t = 0; t < R; t++)
            lhs += U[(t * n + i) * m + k] * V[(t * m + k2) * p + j] * W[(t * n + i2) * p + j2];
        int rhs = (k == k2 && i == i2 && j == j2);
        if ((lhs - rhs) % 2 != 0) bad++;
    }
    free(U); free(V); free(W);
    return bad;
}

static int scheme_tensor_ok(const scheme_t *S) {
    return tensor_ok(S->F, S->f[0], S->f[1], S->f[2], S->R);
}

/* Consistency of the hash maps / buckets / active list with the term list. */
static int structure_ok(const scheme_t *S) {
    int live = 0, members = 0, active = 0;
    for (int q = 0; q < 3; q++)
        for (int t = 0; t < S->R; t++) {
            int b = S->bid[q][t];
            if (b < 0 || b >= S->nbk || !S->bk[b].live) return 0;
            const bucket_t *B = &S->bk[b];
            if (B->pos != q || B->key != S->f[q][t]) return 0;
            if (S->slot[q][t] >= B->cnt || B->mem[S->slot[q][t]] != t) return 0;
            if (bucket_find(S, q, S->f[q][t]) != b) return 0;
        }
    for (int b = 0; b < S->nbk; b++) {
        const bucket_t *B = &S->bk[b];
        if (!B->live) continue;
        live++; members += B->cnt;
        if (B->cnt < 1) return 0;
        if ((B->cnt >= 2) != (B->act >= 0)) return 0;
        if (B->act >= 0) { active++; if (B->act >= S->nact || S->act[B->act] != b) return 0; }
    }
    if (members != 3 * S->R || active != S->nact || live + S->nfree != S->nbk) return 0;
    return 1;
}

/* ---------------------------------------------------------------- moves */
static void dirty_term(scheme_t *S, int t) {
    for (int q = 0; q < 3; q++) mark_dirty(S, S->bid[q][t]);
}

/* [KM, Def. 4] flip on an ordered pair (t, s) sharing the factor at `pos`:
       t: x(x)y(x)z, s: x(x)y'(x)z'  ->  t: x(x)(y+y')(x)z, s: x(x)y'(x)(z+z').
   Returns 0 if there is no flip (no shared factor anywhere). */
static int random_flip(scheme_t *S, rng_t *rng) {
    if (S->nact == 0) return 0;
    const bucket_t *B = &S->bk[S->act[rng_below(rng, S->nact)]];
    int c = B->cnt, pos = B->pos;
    int a = rng_below(rng, c), b = rng_below(rng, c - 1);
    if (b >= a) b++;
    int t = B->mem[a], s = B->mem[b];
    int y = pos == 2 ? 0 : pos + 1, z = pos == 0 ? 2 : pos - 1;
    uint64_t ny = S->f[y][t] ^ S->f[y][s];
    uint64_t nz = S->f[z][s] ^ S->f[z][t];
    set_factor(S, t, y, ny);
    set_factor(S, s, z, nz);
    S->flips++;
    if (!ny || !nz) {   /* only if t, s shared two factors (a missed reduction) */
        int dead[2], k = 0;
        if (!ny) dead[k++] = t;
        if (!nz) dead[k++] = s;
        S->zero_drops += k;
        remove_terms(S, dead, k);
        S->ndirty = 0;  /* indices moved; just re-check everything touched next time */
        for (int q = 0; q < S->R; q++) dirty_term(S, q);
        return 1;
    }
    /* every group containing t or s may now admit a reduction (t and s share
       the bucket at `pos`, so it is pushed twice; harmless) */
    dirty_term(S, t);
    mark_dirty(S, S->bid[y][s]);
    mark_dirty(S, S->bid[z][s]);
    return 1;
}

/* Over F2: among vecs[0..c-1] (c <= 64, nonzero) find t and J (bitmask of
   indices, t not in J) with vecs[t] = XOR of vecs[J].  Returns t or -1. */
static int find_dependency(const uint64_t *vecs, int c, uint64_t *J) {
    uint64_t bv[64], bc[64];
    int piv[64], nb = 0;
    for (int idx = 0; idx < c; idx++) {
        uint64_t v = vecs[idx], combo = 1ULL << idx;
        for (int r = 0; r < nb; r++)
            if ((v >> piv[r]) & 1) { v ^= bv[r]; combo ^= bc[r]; }
        if (!v) { *J = combo & ~(1ULL << idx); return idx; }
        piv[nb] = 63 - __builtin_clzll(v); bv[nb] = v; bc[nb] = combo; nb++;
    }
    return -1;
}

/* [KM, Def. 2 / Prop. 3] reduction inside bucket b: the members share the
   factor x at position pos; if their factors at a second position q are
   linearly dependent, y_t = sum_{i in J} y_i, then drop t and add z_t to z_i
   for i in J (r = third position).  Terms whose factor becomes 0 are dropped.
   Returns 1 if a reduction was applied. */
static int try_reduce_bucket(scheme_t *S, int b) {
    bucket_t *B = &S->bk[b];
    if (!B->live || B->cnt < 2) return 0;
    int c = B->cnt, pos = B->pos;
    if (c > 64) c = 64;            /* only the first 64 members are examined */
    int mem[64];
    memcpy(mem, B->mem, sizeof(int) * c);
    for (int qi = 1; qi <= 2; qi++) {
        int q = (pos + qi) % 3, r = 3 - pos - q;
        int t = -1;
        uint64_t J = 0;
        if (c == 2) {
            if (S->f[q][mem[0]] == S->f[q][mem[1]]) { t = 1; J = 1; }
        } else {
            uint64_t vecs[64];
            for (int a = 0; a < c; a++) vecs[a] = S->f[q][mem[a]];
            t = find_dependency(vecs, c, &J);
        }
        if (t < 0) continue;
        int tt = mem[t];
        uint64_t zt = S->f[r][tt];
        int dead[65], nd = 0;
        dead[nd++] = tt;
        for (uint64_t jj = J; jj; jj &= jj - 1) {
            int i = mem[__builtin_ctzll(jj)];
            uint64_t nz = S->f[r][i] ^ zt;
            set_factor(S, i, r, nz);
            if (!nz) { dead[nd++] = i; S->zero_drops++; }
        }
        S->reductions++;
        remove_terms(S, dead, nd);
        /* indices may have moved: re-examine everything (rare event) */
        S->ndirty = 0;
        for (int i = 0; i < S->R; i++) dirty_term(S, i);
        return 1;
    }
    return 0;
}

/* Process dirty buckets until no reduction applies.  Returns the number of
   reductions applied. */
static int reduce_dirty(scheme_t *S) {
    int count = 0;
    while (S->ndirty > 0) {
        int b = S->dirty[--S->ndirty];
        count += try_reduce_bucket(S, b);
    }
    return count;
}

/* [AIH, Def. 4.1] plus transition on two terms differing in all three factors:
     a(x)b(x)c + a'(x)b'(x)c' -> a(x)(b+b')(x)c + a(x)b'(x)(c+c') + (a+a')(x)b'(x)c'
   (signs vanish over F2), with a random rotation of the positions.  Raises the
   rank by one.  The new terms are not marked dirty, so the move is not undone
   by an immediate reduction.  Returns 0 if no suitable pair was found. */
static int plus_transition(scheme_t *S, rng_t *rng) {
    int R = S->R, i = -1, j = -1;
    if (R < 2 || R + 1 > S->cap) return 0;
    for (int tries = 0; tries < 100; tries++) {
        int a = rng_below(rng, R), b = rng_below(rng, R - 1);
        if (b >= a) b++;
        if (S->f[0][a] != S->f[0][b] && S->f[1][a] != S->f[1][b] && S->f[2][a] != S->f[2][b]) {
            i = a; j = b; break;
        }
    }
    if (i < 0) return 0;
    int A = rng_below(rng, 3), Bp = (A + 1) % 3, C = (A + 2) % 3;
    uint64_t ti[3] = {S->f[0][i], S->f[1][i], S->f[2][i]};
    uint64_t tj[3] = {S->f[0][j], S->f[1][j], S->f[2][j]};
    uint64_t nt[3][3];
    nt[0][A] = ti[A];          nt[0][Bp] = ti[Bp] ^ tj[Bp]; nt[0][C] = ti[C];
    nt[1][A] = ti[A];          nt[1][Bp] = tj[Bp];          nt[1][C] = ti[C] ^ tj[C];
    nt[2][A] = ti[A] ^ tj[A];  nt[2][Bp] = tj[Bp];          nt[2][C] = tj[C];
    int dead[2] = {i, j};
    remove_terms(S, dead, 2);
    for (int k = 0; k < 3; k++) add_term(S, nt[k][0], nt[k][1], nt[k][2]);
    S->ndirty = 0;
    S->plus++;
    return 1;
}

/* ------------------------------------------------------------------ JSON */
static void json_matrix(FILE *fp, uint64_t x, int rows, int cols) {
    fputc('[', fp);
    for (int r = 0; r < rows; r++) {
        fputs(r ? ", [" : "[", fp);
        for (int c = 0; c < cols; c++) fprintf(fp, c ? ", %d" : "%d", (int)((x >> (r * cols + c)) & 1));
        fputc(']', fp);
    }
    fputc(']', fp);
}

static void json_str(FILE *fp, const char *s) {
    fputc('"', fp);
    for (; *s; s++) {
        if (*s == '"' || *s == '\\') { fputc('\\', fp); fputc(*s, fp); }
        else if ((unsigned char)*s < 0x20) fprintf(fp, "\\u%04x", *s);
        else fputc(*s, fp);
    }
    fputc('"', fp);
}

typedef struct { int rank; uint64_t flips; double seconds; } hist_t;

typedef struct {
    int n, m, p, target, quiet, selftest;
    uint64_t seed, max_flips, plus_after, path_limit, check_every, restart_after;
    int plus_max;
    double time_limit;
    const char *out;
    int argc; char **argv;
} opts_t;

static void git_commit(char *buf, size_t n) {
    buf[0] = 0;
    FILE *g = popen("git rev-parse --short HEAD 2>/dev/null", "r");
    if (!g) return;
    if (fgets(buf, (int)n, g)) buf[strcspn(buf, "\r\n")] = 0;
    else buf[0] = 0;
    pclose(g);
}

static int write_json(const char *path, const format_t *F, const uint64_t *u, const uint64_t *v,
                      const uint64_t *w, int R, const opts_t *o, int reached, const scheme_t *S,
                      double secs, const hist_t *hist, int nhist, uint64_t checks,
                      int dead_end, uint64_t isolated, uint64_t restarts) {
    FILE *fp = fopen(path, "w");
    if (!fp) { perror(path); return 0; }
    char commit[64];
    git_commit(commit, sizeof commit);
    /* keys in sorted order, mirroring scheme_io.dump (json.dumps(sort_keys=True)) */
    fprintf(fp, "{\n  \"format\": [%d, %d, %d],\n  \"rank\": %d,\n  \"ring\": \"F2\",\n", F->n, F->m, F->p, R);
    fprintf(fp, "  \"meta\": {\"argv\": [");
    for (int i = 1; i < o->argc; i++) { if (i > 1) fputs(", ", fp); json_str(fp, o->argv[i]); }
    fprintf(fp, "], \"check_every\": %llu, \"dead_end\": %s, \"flips\": %llu, \"git_commit\": ",
            (unsigned long long)o->check_every, dead_end ? "true" : "false", (unsigned long long)S->flips);
    json_str(fp, commit);
    fprintf(fp, ", \"history\": [");
    for (int h = 0; h < nhist; h++)
        fprintf(fp, "%s{\"flips\": %llu, \"rank\": %d, \"seconds\": %.3f}", h ? ", " : "",
                (unsigned long long)hist[h].flips, hist[h].rank, hist[h].seconds);
    fprintf(fp, "], \"invariant_checks\": %llu, \"isolated_escapes\": %llu, \"max_flips\": %llu, \"method\": ",
            (unsigned long long)checks, (unsigned long long)isolated, (unsigned long long)o->max_flips);
    json_str(fp, o->plus_after
        ? "flip graph random walk over F2 (Kauers-Moosbauer arXiv:2212.01175 flips/reductions/Alg. 1) "
          "+ plus transitions (Arai-Ichikawa-Hukushima arXiv:2312.16960 Def. 4.1)"
        : "flip graph random walk over F2 (Kauers-Moosbauer arXiv:2212.01175 flips/reductions/Alg. 1)");
    fprintf(fp, ", \"path_limit\": %llu, \"plus\": %llu, \"plus_after\": %llu, \"plus_max\": %d, "
                "\"reached\": %s, \"reached_rank\": %d, \"reductions\": %llu, \"restart_after\": %llu, "
                "\"restarts\": %llu, \"seconds\": %.3f, \"seed\": %llu, "
                "\"steps_total\": %llu, \"success\": %s, \"target\": %d, \"time_limit\": %g, \"tool\": ",
            (unsigned long long)o->path_limit, (unsigned long long)S->plus, (unsigned long long)o->plus_after,
            o->plus_max, reached ? "true" : "false", R, (unsigned long long)S->reductions,
            (unsigned long long)o->restart_after, (unsigned long long)restarts, secs,
            (unsigned long long)o->seed, (unsigned long long)S->flips, reached ? "true" : "false",
            o->target, o->time_limit);
    json_str(fp, FG_VERSION);
    fprintf(fp, ", \"zero_drops\": %llu},\n  \"terms\": [\n", (unsigned long long)S->zero_drops);
    for (int t = 0; t < R; t++) {
        fputs("    {\"U\": ", fp); json_matrix(fp, u[t], F->n, F->m);
        fputs(", \"V\": ", fp);   json_matrix(fp, v[t], F->m, F->p);
        fputs(", \"W\": ", fp);   json_matrix(fp, w[t], F->n, F->p);
        fputs(t + 1 < R ? "},\n" : "}\n", fp);
    }
    fputs("  ]\n}\n", fp);
    int ok = !ferror(fp);
    if (fclose(fp) != 0) ok = 0;
    return ok;
}

/* ---------------------------------------------------------------- search */
typedef struct {
    int rank;                    /* best rank found */
    int reached;
    int dead_end;                /* stopped because the scheme had no flip and plus was off */
    uint64_t isolated;           /* times an isolated scheme was escaped by a plus transition */
    uint64_t restarts;           /* restarts from the standard scheme (restart_after) */
    double seconds;
    uint64_t checks;
    uint64_t *bu, *bv, *bw;      /* best scheme */
    hist_t hist[600];
    int nhist;
} result_t;

static void fatal_invariant(const char *where, uint64_t flips) {
    fprintf(stderr, "FATAL: invariant (Brent equations mod 2) violated %s at flip %llu\n",
            where, (unsigned long long)flips);
    exit(4);
}

/* Single-chain search.  [KM, Alg. 1] walks (random flips, reductions checked
   on the touched groups after every flip).  Options:
     plus_after K  [AIH, Def. 4.1] plus transition after K flips without a
                   reduction, while the rank is < level + plus_max (level = best
                   rank of the current restart).
     path_limit L  after L flips without reaching a new level, go back to the
                   saved scheme of the current level ([KM, Alg. 2], pool size 1).
     restart_after N  after N flips without a new level, start over from the
                   standard scheme (the global best is kept for the output).
   An isolated scheme (no two terms share a factor, so no flip exists) is left
   by a plus transition when they are enabled; otherwise the search stops. */
static void search(const format_t *F, const opts_t *o, result_t *res, scheme_t *S, rng_t *rng) {
    int R0 = F->n * F->m * F->p;
    double t0 = now_sec();
    uint64_t *cu = xmalloc(sizeof(uint64_t) * S->cap), *cv = xmalloc(sizeof(uint64_t) * S->cap),
             *cw = xmalloc(sizeof(uint64_t) * S->cap);   /* best scheme of the current restart */
    standard_scheme(F, res->bu, res->bv, res->bw);
    res->checks = 0;
    res->rank = R0; res->nhist = 0; res->reached = 0; res->dead_end = 0; res->isolated = 0;
    res->restarts = 0;
    uint64_t next_check = o->check_every;
    int pmax = o->plus_max ? o->plus_max : 1;
    if (!o->quiet) printf("start rank %d\n", R0);
    while (res->rank > o->target) {
        /* (re)start from the standard scheme */
        standard_scheme(F, cu, cv, cw);
        scheme_load(S, cu, cv, cw, R0);
        if (!scheme_tensor_ok(S)) fatal_invariant("on the start scheme", S->flips);
        res->checks++;
        int level = R0, stop = 0;
        uint64_t since_red = 0, walk = 0, since_level = 0;
        while (level > o->target) {
            if (o->max_flips && S->flips >= o->max_flips) { stop = 1; break; }
            if ((S->flips & 4095) == 0 && o->time_limit > 0 && now_sec() - t0 >= o->time_limit) { stop = 1; break; }
            if (o->restart_after && since_level >= o->restart_after) break;
            if (!random_flip(S, rng)) {
                if (!o->plus_after) { res->dead_end = 1; stop = 1; break; }
                if (S->R >= level + pmax) scheme_load(S, cu, cv, cw, level);
                if (!plus_transition(S, rng)) { res->dead_end = 1; stop = 1; break; }
                res->isolated++;
                since_red = 0;
                continue;
            }
            since_red++; walk++; since_level++;
            if (S->ndirty && reduce_dirty(S)) since_red = 0;
            if (S->R < level) {
                if (!scheme_tensor_ok(S)) fatal_invariant("on reaching a new level", S->flips);
                res->checks++;
                level = S->R;
                memcpy(cu, S->f[0], sizeof(uint64_t) * level);
                memcpy(cv, S->f[1], sizeof(uint64_t) * level);
                memcpy(cw, S->f[2], sizeof(uint64_t) * level);
                walk = 0; since_level = 0;
                if (level < res->rank) {
                    memcpy(res->bu, cu, sizeof(uint64_t) * level);
                    memcpy(res->bv, cv, sizeof(uint64_t) * level);
                    memcpy(res->bw, cw, sizeof(uint64_t) * level);
                    res->rank = level;
                    double el = now_sec() - t0;
                    if (res->nhist < 600) res->hist[res->nhist++] = (hist_t){level, S->flips, el};
                    if (!o->quiet) {
                        printf("rank %d at flip %llu (%.3fs, restart %llu)\n", level,
                               (unsigned long long)S->flips, el, (unsigned long long)res->restarts);
                        fflush(stdout);
                    }
                }
                continue;
            }
            if (o->plus_after && since_red >= o->plus_after && S->R < level + pmax) {
                if (plus_transition(S, rng)) since_red = 0;
            }
            if (o->path_limit && walk >= o->path_limit) {
                scheme_load(S, cu, cv, cw, level);
                walk = 0; since_red = 0;
            }
            if (o->check_every && S->flips >= next_check) {
                if (!scheme_tensor_ok(S)) fatal_invariant("in the periodic check", S->flips);
                res->checks++;
                next_check = S->flips + o->check_every;
            }
        }
        if (stop || res->rank <= o->target) break;
        res->restarts++;
    }
    free(cu); free(cv); free(cw);
    res->seconds = now_sec() - t0;
    res->reached = res->rank <= o->target;
}

/* -------------------------------------------------------------- selftest */
static int selftest(void) {
    double t0 = now_sec();
    int ok = 1;
    rng_t rng;

    /* (a) single-bit corruptions of valid schemes are rejected by both checkers */
    {
        int dims[][3] = {{2, 2, 2}, {3, 3, 3}, {2, 3, 4}, {4, 4, 4}};
        long tried = 0, missed = 0;
        for (int d = 0; d < 4; d++) {
            format_t F; format_init(&F, dims[d][0], dims[d][1], dims[d][2]);
            int R = F.n * F.m * F.p;
            uint64_t *f[3];
            for (int q = 0; q < 3; q++) f[q] = xmalloc(sizeof(uint64_t) * R);
            for (int variant = 0; variant < 2; variant++) {
                int Rv = R;
                if (variant == 0) {
                    standard_scheme(&F, f[0], f[1], f[2]);
                } else {
                    /* a non-standard valid scheme: 20000 flips + reductions from the standard one */
                    scheme_t S; scheme_alloc(&S, &F, R + 8);
                    standard_scheme(&F, f[0], f[1], f[2]);
                    scheme_load(&S, f[0], f[1], f[2], R);
                    rng_seed(&rng, 777 + d);
                    for (int s = 0; s < 20000; s++) { random_flip(&S, &rng); reduce_dirty(&S); }
                    Rv = S.R;
                    for (int q = 0; q < 3; q++) memcpy(f[q], S.f[q], sizeof(uint64_t) * Rv);
                    scheme_free(&S);
                }
                if (!tensor_ok(&F, f[0], f[1], f[2], Rv) || brent_failures_naive(&F, f[0], f[1], f[2], Rv)) {
                    printf("FAIL (a): valid <%d,%d,%d> scheme rejected\n", F.n, F.m, F.p); ok = 0;
                }
                int width[3] = {F.NM, F.MP, F.NP};
                int naive = d < 3;   /* the naive checker is O(n^2 m^2 p^2 R); skip it on <4,4,4> */
                for (int t = 0; t < Rv; t++) for (int q = 0; q < 3; q++) for (int bit = 0; bit < width[q]; bit++) {
                    f[q][t] ^= 1ULL << bit;
                    tried++;
                    if (tensor_ok(&F, f[0], f[1], f[2], Rv)) { missed++; }
                    if (naive && brent_failures_naive(&F, f[0], f[1], f[2], Rv) == 0) { missed++; }
                    f[q][t] ^= 1ULL << bit;
                }
            }
            for (int q = 0; q < 3; q++) free(f[q]);
            free(F.target);
        }
        printf("[a] %ld single-bit corruptions of valid <2,2,2>, <3,3,3>, <2,3,4>, <4,4,4> schemes "
               "(standard + flipped/reduced): "
               "%ld accepted by a checker (must be 0)\n", tried, missed);
        if (missed) ok = 0;
    }

    /* (b) >= 10^6 random moves on <3,3,3>, full invariant every 10^4 moves */
    {
        format_t F; format_init(&F, 3, 3, 3);
        scheme_t S; scheme_alloc(&S, &F, 64);
        uint64_t u[27], v[27], w[27];
        standard_scheme(&F, u, v, w);
        scheme_load(&S, u, v, w, 27);
        rng_seed(&rng, 12345);
        long moves = 0, checks = 0;
        int minr = 27, maxr = 27;
        for (; moves < 1000000; moves++) {
            if (moves % 1000 == 999 && S.R < 40) plus_transition(&S, &rng);
            else random_flip(&S, &rng);
            reduce_dirty(&S);
            if (S.R < minr) minr = S.R;
            if (S.R > maxr) maxr = S.R;
            if ((moves + 1) % 10000 == 0) {
                checks++;
                if (!scheme_tensor_ok(&S) || !structure_ok(&S)) {
                    printf("FAIL (b): invariant broken after %ld moves\n", moves + 1); ok = 0; break;
                }
                if ((moves + 1) % 100000 == 0 &&
                    brent_failures_naive(&F, S.f[0], S.f[1], S.f[2], S.R) != 0) {
                    printf("FAIL (b): naive checker rejects after %ld moves\n", moves + 1); ok = 0; break;
                }
            }
        }
        printf("[b] %ld random moves on <3,3,3> (%llu flips, %llu reductions, %llu plus, rank range %d..%d): "
               "%ld full invariant + structure checks %s\n", moves, (unsigned long long)S.flips,
               (unsigned long long)S.reductions, (unsigned long long)S.plus, minr, maxr, checks,
               ok ? "passed" : "FAILED");
        scheme_free(&S); free(F.target);
    }

    /* (c) the search finds <2,2,2> rank 7 (and the result passes both checkers) */
    {
        format_t F; format_init(&F, 2, 2, 2);
        scheme_t S; scheme_alloc(&S, &F, 16);
        opts_t o = {0};
        o.n = o.m = o.p = 2; o.target = 7; o.quiet = 1; o.seed = 1;
        o.max_flips = 10000000; o.path_limit = 100000; o.check_every = 1000;
        result_t res;
        res.bu = xmalloc(8 * 16); res.bv = xmalloc(8 * 16); res.bw = xmalloc(8 * 16);
        rng_seed(&rng, o.seed);
        search(&F, &o, &res, &S, &rng);
        long nf = brent_failures_naive(&F, res.bu, res.bv, res.bw, res.rank);
        int tk = tensor_ok(&F, res.bu, res.bv, res.bw, res.rank);
        printf("[c] <2,2,2>: rank %d after %llu flips (%.3fs); tensor check %s, naive Brent check %ld failures\n",
               res.rank, (unsigned long long)S.flips, res.seconds, tk ? "OK" : "FAILED", nf);
        if (res.rank != 7 || nf || !tk) ok = 0;
        free(res.bu); free(res.bv); free(res.bw);
        scheme_free(&S); free(F.target);
    }
    printf("selftest %s in %.1fs\n", ok ? "PASSED" : "FAILED", now_sec() - t0);
    return ok ? 0 : 1;
}

/* ------------------------------------------------------------------ main */
static void usage(void) {
    fprintf(stderr,
        "usage: fg --format N M P --target R --seed S [--time-limit SEC] [--max-flips F]\n"
        "          [--plus-after K] [--plus-max D] [--restart-after N] [--path-limit L]\n"
        "          [--check-every C] [--out FILE.json] [--quiet]\n"
        "       fg --selftest\n"
        "defaults: --plus-after 1000 --plus-max 1 --restart-after 20000000 --path-limit 0\n"
        "          --check-every 1000000 (0 disables plus transitions / restarts / path limit / periodic checks)\n");
    exit(2);
}

static uint64_t parse_u64(const char *s) {
    char *e; unsigned long long x = strtoull(s, &e, 10);
    if (*e) { fprintf(stderr, "bad number: %s\n", s); usage(); }
    return x;
}

int main(int argc, char **argv) {
    opts_t o;
    memset(&o, 0, sizeof o);
    o.n = o.m = o.p = 0; o.target = -1;
    /* defaults (tuned on <3,3,4> and <4,4,4>, see README.md); 0 disables each */
    o.plus_after = 1000; o.plus_max = 1; o.restart_after = 20000000;
    o.path_limit = 0; o.check_every = 1000000;
    o.argc = argc; o.argv = argv;
    int have_seed = 0;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
#define NEED(k) do { if (i + (k) >= argc) usage(); } while (0)
        if (!strcmp(a, "--selftest")) o.selftest = 1;
        else if (!strcmp(a, "--format")) { NEED(3); o.n = atoi(argv[++i]); o.m = atoi(argv[++i]); o.p = atoi(argv[++i]); }
        else if (!strcmp(a, "--target")) { NEED(1); o.target = atoi(argv[++i]); }
        else if (!strcmp(a, "--seed")) { NEED(1); o.seed = parse_u64(argv[++i]); have_seed = 1; }
        else if (!strcmp(a, "--time-limit")) { NEED(1); o.time_limit = atof(argv[++i]); }
        else if (!strcmp(a, "--max-flips")) { NEED(1); o.max_flips = parse_u64(argv[++i]); }
        else if (!strcmp(a, "--plus-after")) { NEED(1); o.plus_after = parse_u64(argv[++i]); }
        else if (!strcmp(a, "--plus-max")) { NEED(1); o.plus_max = atoi(argv[++i]); }
        else if (!strcmp(a, "--restart-after")) { NEED(1); o.restart_after = parse_u64(argv[++i]); }
        else if (!strcmp(a, "--path-limit")) { NEED(1); o.path_limit = parse_u64(argv[++i]); }
        else if (!strcmp(a, "--check-every")) { NEED(1); o.check_every = parse_u64(argv[++i]); }
        else if (!strcmp(a, "--out")) { NEED(1); o.out = argv[++i]; }
        else if (!strcmp(a, "--quiet")) o.quiet = 1;
        else { fprintf(stderr, "unknown argument: %s\n", a); usage(); }
#undef NEED
    }
    if (o.selftest) return selftest();
    if (o.n < 1 || o.m < 1 || o.p < 1 || o.target < 0 || !have_seed) usage();
    if (o.n * o.m > 64 || o.m * o.p > 64 || o.n * o.p > 64) {
        fprintf(stderr, "format too large: each factor matrix must have <= 64 entries\n");
        return 2;
    }
    format_t F; format_init(&F, o.n, o.m, o.p);
    int R0 = o.n * o.m * o.p;
    if (o.plus_max < 1) o.plus_max = 1;
    scheme_t S; scheme_alloc(&S, &F, R0 + o.plus_max + 8);
    result_t res;
    res.bu = xmalloc(sizeof(uint64_t) * (R0 + 8));
    res.bv = xmalloc(sizeof(uint64_t) * (R0 + 8));
    res.bw = xmalloc(sizeof(uint64_t) * (R0 + 8));
    rng_t rng; rng_seed(&rng, o.seed);
    search(&F, &o, &res, &S, &rng);

    /* final checks of the best scheme: the invariant and the independent naive checker */
    if (!tensor_ok(&F, res.bu, res.bv, res.bw, res.rank)) fatal_invariant("on the final scheme", S.flips);
    res.checks++;
    long nf = brent_failures_naive(&F, res.bu, res.bv, res.bw, res.rank);
    if (nf) {
        fprintf(stderr, "FATAL: naive Brent checker rejects the final scheme (%ld failures)\n", nf);
        return 4;
    }
    if (o.out) {
        if (!write_json(o.out, &F, res.bu, res.bv, res.bw, res.rank, &o, res.reached, &S, res.seconds,
                        res.hist, res.nhist, res.checks, res.dead_end, res.isolated, res.restarts)) {
            fprintf(stderr, "failed to write %s\n", o.out);
            return 3;
        }
        if (!o.quiet) printf("wrote %s (rank %d, reached=%d)\n", o.out, res.rank, res.reached);
    }
    if (res.dead_end && !o.quiet)
        printf("stopped: rank-%d scheme has no flips (isolated); use --plus-after K > 0 to escape\n", S.R);
    printf("RESULT format=%dx%dx%d rank=%d target=%d reached=%d flips=%llu seconds=%.3f\n",
           o.n, o.m, o.p, res.rank, o.target, res.reached, (unsigned long long)S.flips, res.seconds);
    scheme_free(&S);
    free(res.bu); free(res.bv); free(res.bw); free(F.target);
    return 0;
}
