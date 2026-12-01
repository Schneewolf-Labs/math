/* F2 flip graph: Kauers--Moosbauer, arXiv:2212.01175, Def. 2/4,
 * Prop. 3; plus transitions: Arai--Ichikawa--Hukushima,
 * arXiv:2312.16960, Def. 4.1. See README.md for identities and policy. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CAP 514                 /* 8^3 standard terms, plus one, plus spare */
#define HASH 1024
#define GROUPS (3 * CAP)
#define CHECK_EVERY UINT64_C(10000)
#define PATH_LIMIT UINT64_C(1000000)

typedef struct { uint64_t f[3]; } Term;
typedef struct {
    uint64_t value;
    int head, count, hash_next, candidate;
    bool dirty;
} Group;
typedef struct {
    Term term[CAP];
    int live[CAP], live_pos[CAP], free_term[CAP], nfree, rank;
    int group[CAP][3], next[CAP][3], prev[CAP][3];
    Group g[GROUPS];
    int hash[3][HASH], free_group[3][CAP], nfree_group[3];
    int candidates[GROUPS], ncandidates, dirty[GROUPS], ndirty;
    uint64_t rng, flips, reductions, plus, zero_drops;
} Walker;
typedef struct { int n, m, p, bits[3]; } Format;
typedef struct {
    Format fmt;
    int target, plus_max, argc;
    char **argv;
    uint64_t seed, max_flips, plus_after, restart_after, path_limit, check_every;
    double time_limit;
    const char *out, *init;
    bool quiet;
} Options;
typedef struct { int rank; uint64_t flips; double seconds; } History;
typedef struct {
    Term terms[CAP];
    int rank;
    uint64_t flips, reductions, plus, zero_drops, checks, resets;
    uint64_t restarts, isolated;
    bool dead_end;
    History history[CAP];
    int nhistory;
    double seconds;
} Result;

static void die(const char *message) {
    fprintf(stderr, "fg: %s\n", message);
    exit(4);
}

static void usage_error(const char *message) {
    fprintf(stderr, "fg: %s\n", message);
    exit(2);
}

static double now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) die("clock_gettime failed");
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* SplitMix64, including the seed 0. No libc RNG or randomized hash order. */
static uint64_t random64(Walker *w) {
    uint64_t z = (w->rng += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static unsigned bounded(Walker *w, unsigned n) {
    assert(n);
    /* Unbiased rejection, including on platforms without __int128. */
    uint64_t threshold = -((uint64_t)n) % n, r;
    do { r = random64(w); } while (r < threshold);
    return (unsigned)(r % n);
}

static unsigned hash_value(uint64_t v) {
    v ^= v >> 33;
    v *= UINT64_C(0xff51afd7ed558ccd);
    v ^= v >> 33;
    return (unsigned)v & (HASH - 1);
}

static void mark(Walker *w, int g) {
    if (!w->g[g].dirty) {
        assert(w->ndirty < GROUPS);
        w->dirty[w->ndirty++] = g;
        w->g[g].dirty = true;
    }
}

static void clear_dirty(Walker *w) {
    while (w->ndirty) w->g[w->dirty[--w->ndirty]].dirty = false;
}

static void candidate_add(Walker *w, int g) {
    w->g[g].candidate = w->ncandidates;
    w->candidates[w->ncandidates++] = g;
}

static void candidate_remove(Walker *w, int g) {
    int idx = w->g[g].candidate;
    int last = w->candidates[--w->ncandidates];
    w->candidates[idx] = last;
    w->g[last].candidate = idx;
    w->g[g].candidate = -1;
}

static void link_factor(Walker *w, int t, int pos) {
    uint64_t value = w->term[t].f[pos];
    unsigned h = hash_value(value);
    int g = w->hash[pos][h];
    while (g >= 0 && w->g[g].value != value) g = w->g[g].hash_next;
    if (g < 0) {
        assert(w->nfree_group[pos]);
        g = w->free_group[pos][--w->nfree_group[pos]];
        /* A recycled slot may still have a queued dirty entry. Keep its flag. */
        w->g[g].value = value;
        w->g[g].head = -1;
        w->g[g].count = 0;
        w->g[g].candidate = -1;
        w->g[g].hash_next = w->hash[pos][h];
        w->hash[pos][h] = g;
    }
    int head = w->g[g].head;
    w->group[t][pos] = g;
    w->next[t][pos] = head;
    w->prev[t][pos] = -1;
    if (head >= 0) w->prev[head][pos] = t;
    w->g[g].head = t;
    if (++w->g[g].count == 2) candidate_add(w, g);
    mark(w, g);
}

static void unlink_factor(Walker *w, int t, int pos) {
    int g = w->group[t][pos], prev = w->prev[t][pos], next = w->next[t][pos];
    if (prev >= 0) w->next[prev][pos] = next;
    else w->g[g].head = next;
    if (next >= 0) w->prev[next][pos] = prev;
    if (w->g[g].count-- == 2) candidate_remove(w, g);
    mark(w, g);
    if (!w->g[g].count) {
        unsigned h = hash_value(w->g[g].value);
        int *link = &w->hash[pos][h];
        while (*link != g) link = &w->g[*link].hash_next;
        *link = w->g[g].hash_next;
        w->free_group[pos][w->nfree_group[pos]++] = g;
    }
}

static void set_factor(Walker *w, int t, int pos, uint64_t value) {
    unlink_factor(w, t, pos);
    w->term[t].f[pos] = value;
    link_factor(w, t, pos);
    for (int q = 0; q < 3; ++q) mark(w, w->group[t][q]);
}

static void add_term(Walker *w, Term term) {
    assert(w->nfree);
    int t = w->free_term[--w->nfree];
    w->term[t] = term;
    w->live_pos[t] = w->rank;
    w->live[w->rank++] = t;
    for (int q = 0; q < 3; ++q) link_factor(w, t, q);
}

static void remove_term(Walker *w, int t) {
    for (int q = 0; q < 3; ++q) unlink_factor(w, t, q);
    int idx = w->live_pos[t], last = w->live[--w->rank];
    w->live[idx] = last;
    w->live_pos[last] = idx;
    w->live_pos[t] = -1;
    w->free_term[w->nfree++] = t;
}

static void load_terms(Walker *w, const Term *terms, int rank) {
    /* Preserve RNG and statistics across path resets. */
    w->rank = w->ncandidates = w->ndirty = 0;
    w->nfree = CAP;
    for (int t = 0; t < CAP; ++t) {
        w->free_term[t] = CAP - 1 - t;
        w->live_pos[t] = -1;
    }
    memset(w->g, 0, sizeof(w->g));
    for (int q = 0; q < 3; ++q) {
        for (int h = 0; h < HASH; ++h) w->hash[q][h] = -1;
        w->nfree_group[q] = CAP;
        for (int g = 0; g < CAP; ++g) w->free_group[q][g] = q * CAP + CAP - 1 - g;
    }
    for (int t = 0; t < rank; ++t) add_term(w, terms[t]);
    clear_dirty(w);
}

static int standard(Format f, Term *terms) {
    int r = 0;
    for (int i = 0; i < f.n; ++i)
        for (int k = 0; k < f.m; ++k)
            for (int j = 0; j < f.p; ++j)
                terms[r++] = (Term){{UINT64_C(1) << (i*f.m+k),
                    UINT64_C(1) << (k*f.p+j), UINT64_C(1) << (i*f.p+j)}};
    return r;
}

static int group_member(Walker *w, int g, int index) {
    int t = w->g[g].head, pos = g / CAP;
    while (index--) t = w->next[t][pos];
    return t;
}

static bool random_flip(Walker *w) {
    if (!w->ncandidates) return false;
    /* Uniform eligible factor group, then uniform ordered pair within it. */
    int g = w->candidates[bounded(w, (unsigned)w->ncandidates)];
    int pos = g / CAP, count = w->g[g].count;
    int a = (int)bounded(w, (unsigned)count);
    int b = (int)bounded(w, (unsigned)(count - 1));
    if (b >= a) ++b;
    int t = group_member(w, g, a), s = group_member(w, g, b);
    int y = (pos + 1) % 3, z = (pos + 2) % 3;
    uint64_t ty = w->term[t].f[y] ^ w->term[s].f[y];
    uint64_t sz = w->term[s].f[z] ^ w->term[t].f[z];
    set_factor(w, t, y, ty);
    set_factor(w, s, z, sz);
    if (!ty) { remove_term(w, t); ++w->zero_drops; }
    if (!sz) { remove_term(w, s); ++w->zero_drops; }
    ++w->flips;
    return true;
}

/* Find a dependency among at most 65 vectors: vector[dep] = XOR combo.
 * Only earlier independent vectors enter combo, so 64 bits suffice even
 * when the dependent vector is number 65. */
static int dependency(Walker *w, const int *ids, int count, int q, uint64_t *combo) {
    if (count == 2) {
        *combo = 1;
        return w->term[ids[0]].f[q] == w->term[ids[1]].f[q] ? 1 : -1;
    }
    uint64_t basis[64] = {0}, combinations[64] = {0};
    for (int i = 0; i < count; ++i) {
        uint64_t v = w->term[ids[i]].f[q], c = 0;
        while (v) {
            int bit = 63 - __builtin_clzll(v);
            if (!basis[bit]) {
                assert(i < 64);
                basis[bit] = v;
                combinations[bit] = c ^ (UINT64_C(1) << i);
                break;
            }
            v ^= basis[bit];
            c ^= combinations[bit];
        }
        if (!v) { *combo = c; return i; }
    }
    return -1;
}

static void reduce_dirty(Walker *w) {
    while (w->ndirty) {
        int g = w->dirty[--w->ndirty];
        w->g[g].dirty = false;
        if (w->g[g].count < 2) continue;
        int pos = g / CAP, ids[65], count = 0;
        for (int t = w->g[g].head; t >= 0 && count < 65; t = w->next[t][pos])
            ids[count++] = t;
        for (int offset = 1; offset <= 2; ++offset) {
            int q = (pos + offset) % 3, r = 3 - pos - q;
            uint64_t combo;
            int dep = dependency(w, ids, count, q, &combo);
            if (dep < 0) continue;
            int t = ids[dep];
            uint64_t z = w->term[t].f[r];
            while (combo) {
                int i = __builtin_ctzll(combo);
                combo &= combo - 1;
                int s = ids[i];
                uint64_t nz = w->term[s].f[r] ^ z;
                set_factor(w, s, r, nz);
                if (!nz) { remove_term(w, s); ++w->zero_drops; }
            }
            remove_term(w, t);
            ++w->reductions;
            break;
        }
    }
}

static bool plus_transition(Walker *w) {
    if (w->rank < 2 || w->rank >= CAP - 1) return false;
    for (int attempt = 0; attempt < 100; ++attempt) {
        int a = (int)bounded(w, (unsigned)w->rank);
        int b = (int)bounded(w, (unsigned)(w->rank - 1));
        if (b >= a) ++b;
        int i = w->live[a], j = w->live[b];
        Term t = w->term[i], s = w->term[j];
        if (t.f[0] == s.f[0] || t.f[1] == s.f[1] || t.f[2] == s.f[2]) continue;
        int x = (int)bounded(w, 3), y = (x + 1) % 3, z = (x + 2) % 3;
        Term extra = t;
        extra.f[y] = s.f[y];
        extra.f[z] ^= s.f[z];
        set_factor(w, i, y, t.f[y] ^ s.f[y]);
        set_factor(w, j, x, t.f[x] ^ s.f[x]);
        add_term(w, extra);
        /* As in the reference: do not immediately reduce away the plus. */
        clear_dirty(w);
        ++w->plus;
        return true;
    }
    return false;
}

/* Full Brent tensor, one W mask per (U,V) entry. RHS built independently
 * from k=k', i=i', j=j'; this does NOT compare with a saved initial tensor. */
static bool check_terms(Format f, const Term *terms, int rank) {
    uint64_t tensor[64 * 64] = {0};
    for (int t = 0; t < rank; ++t) {
        for (int q = 0; q < 3; ++q)
            if (!terms[t].f[q] || (f.bits[q] < 64 && (terms[t].f[q] >> f.bits[q])))
                return false;
        uint64_t u = terms[t].f[0];
        while (u) {
            int a = __builtin_ctzll(u); u &= u - 1;
            uint64_t v = terms[t].f[1];
            while (v) {
                int b = __builtin_ctzll(v); v &= v - 1;
                tensor[a * f.bits[1] + b] ^= terms[t].f[2];
            }
        }
    }
    for (int a = 0; a < f.bits[0]; ++a)
        for (int b = 0; b < f.bits[1]; ++b) {
            uint64_t expected = a % f.m == b / f.p ?
                UINT64_C(1) << ((a / f.m) * f.p + b % f.p) : 0;
            if (tensor[a * f.bits[1] + b] != expected) return false;
        }
    return true;
}

static void snapshot(Walker *w, Term *terms) {
    for (int t = 0; t < w->rank; ++t) terms[t] = w->term[w->live[t]];
}

static bool check_walker(Format f, Walker *w) {
    Term terms[CAP];
    snapshot(w, terms);
    return check_terms(f, terms, w->rank);
}

static void check_buckets(Walker *w) {
    int seen[CAP][3] = {{0}}, candidate_count = 0;
    for (int q = 0; q < 3; ++q) {
        int groups = 0, total = 0;
        for (int h = 0; h < HASH; ++h) {
            int chain = 0;
            for (int g = w->hash[q][h]; g >= 0; g = w->g[g].hash_next) {
                assert(++chain <= CAP && g / CAP == q);
                assert(hash_value(w->g[g].value) == (unsigned)h);
                int count = 0, prev = -1;
                for (int t = w->g[g].head; t >= 0; t = w->next[t][q]) {
                    assert(t < CAP && ++count <= CAP && w->live_pos[t] >= 0);
                    assert(w->group[t][q] == g && w->prev[t][q] == prev);
                    assert(w->term[t].f[q] == w->g[g].value && !seen[t][q]++);
                    prev = t;
                }
                assert(count && count == w->g[g].count);
                if (count >= 2) {
                    assert(w->g[g].candidate >= 0 && w->g[g].candidate < w->ncandidates);
                    assert(w->candidates[w->g[g].candidate] == g);
                    ++candidate_count;
                } else assert(w->g[g].candidate == -1);
                total += count;
                ++groups;
            }
        }
        assert(total == w->rank && groups + w->nfree_group[q] == CAP);
    }
    assert(candidate_count == w->ncandidates && w->rank + w->nfree == CAP);
    for (int i = 0; i < w->rank; ++i) {
        int t = w->live[i];
        assert(w->live_pos[t] == i && seen[t][0] && seen[t][1] && seen[t][2]);
    }
}

#include "init_json.h"

static Result search(Options o) {
    Walker *w = calloc(1, sizeof(*w));
    if (!w) die("out of memory");
    Result result = {0};
    Term initial[CAP], level_terms[CAP];
    int initial_rank;
    if (o.init) {
        FILE *file = fopen(o.init, "r");
        if (!file) usage_error("cannot open --init file");
        bool valid = read_init(file, o.fmt, initial, &initial_rank);
        fclose(file);
        if (!valid) usage_error("invalid --init: expected matching F2 scheme with full Brent invariant");
    } else initial_rank = standard(o.fmt, initial);
    int level = initial_rank;
    result.rank = initial_rank;
    memcpy(result.terms, initial, sizeof(Term) * initial_rank);
    memcpy(level_terms, initial, sizeof(Term) * initial_rank);
    w->rng = o.seed;
    load_terms(w, initial, initial_rank);
    double start = now();
    if (!check_walker(o.fmt, w)) die("invalid starting scheme");
    ++result.checks;
    uint64_t since = 0, path = 0, since_level = 0;
    while (result.rank > o.target && (!o.max_flips || w->flips < o.max_flips)) {
        if (o.time_limit > 0 && now() - start >= o.time_limit) break;
        bool restart = o.restart_after && since_level >= o.restart_after;
        if (!restart && !w->ncandidates) {
            /* Dead ends must not silently terminate a useful search. Prefer a
             * plus when enabled, otherwise restart. An isolated init cannot
             * escape by reloading itself, so it needs an emergency plus. */
            if ((o.plus_after || (!path && level == initial_rank)) &&
                plus_transition(w)) {
                ++result.isolated;
                since = 0;
                continue;
            }
            if (w->rank < 2 && initial_rank < 2) {
                result.dead_end = true; /* singleton tensor has no possible move */
                break;
            }
            restart = true;
        }
        if (restart) {
            load_terms(w, initial, initial_rank);
            level = initial_rank;
            memcpy(level_terms, initial, sizeof(Term) * initial_rank);
            since = path = since_level = 0;
            ++result.restarts;
            if (!check_walker(o.fmt, w)) die("restart invariant failure");
            ++result.checks;
            continue;
        }
        int before = w->rank;
        if (!random_flip(w)) die("candidate list lost a legal flip");
        ++path; ++since; ++since_level;
        reduce_dirty(w);
        if (w->rank < before) since = 0;
        if (w->rank < level) {
            snapshot(w, level_terms);
            level = w->rank;
            if (!check_terms(o.fmt, level_terms, level)) die("invariant failed at new level");
            ++result.checks;
            path = since_level = 0;
            if (level < result.rank) {
                memcpy(result.terms, level_terms, sizeof(Term) * level);
                result.rank = level;
                double elapsed = now() - start;
                result.history[result.nhistory++] = (History){level, w->flips, elapsed};
                if (!o.quiet) {
                    printf("rank %d at flip %" PRIu64 " (%.6fs, restart %" PRIu64 ")\n",
                           level, w->flips, elapsed, result.restarts);
                    fflush(stdout);
                }
            }
        }
        if (o.check_every && w->flips % o.check_every == 0) {
            if (!check_walker(o.fmt, w)) die("periodic invariant failure");
            ++result.checks;
        }
        if (result.rank <= o.target) break;
        if (o.plus_after && since >= o.plus_after &&
            (uint64_t)w->rank < (uint64_t)level + o.plus_max && plus_transition(w))
            since = 0;
        if (o.path_limit && path >= o.path_limit) {
            load_terms(w, level_terms, level);
            path = since = 0; /* a path reset does NOT reset restart stagnation */
            ++result.resets;
        }
    }
    if (!check_terms(o.fmt, result.terms, result.rank) || !check_walker(o.fmt, w))
        die("final invariant failure");
    result.checks += 2;
    result.flips = w->flips;
    result.reductions = w->reductions;
    result.plus = w->plus;
    result.zero_drops = w->zero_drops;
    result.seconds = now() - start;
    free(w);
    return result;
}

static void matrix_json(FILE *file, uint64_t bits, int rows, int cols) {
    fputc('[', file);
    for (int r = 0; r < rows; ++r) {
        fprintf(file, "%s[", r ? "," : "");
        for (int c = 0; c < cols; ++c)
            fprintf(file, "%s%d", c ? "," : "", (int)((bits >> (r*cols+c)) & 1));
        fputc(']', file);
    }
    fputc(']', file);
}

static void json_string(FILE *file, const char *s) {
    fputc('"', file);
    for (; *s; ++s) {
        unsigned char c = (unsigned char)*s;
        if (c == '"' || c == '\\') fputc('\\', file);
        if (c < 32) fprintf(file, "\\u%04x", c);
        else fputc(c, file);
    }
    fputc('"', file);
}

static void write_json(Options o, const Result *r) {
    FILE *file = fopen(o.out, "w");
    if (!file) { perror(o.out); exit(3); }
    fprintf(file, "{\n  \"format\":[%d,%d,%d],\"rank\":%d,\"ring\":\"F2\",\n  \"terms\":[\n",
            o.fmt.n, o.fmt.m, o.fmt.p, r->rank);
    for (int t = 0; t < r->rank; ++t) {
        fputs("    {\"U\":", file); matrix_json(file, r->terms[t].f[0], o.fmt.n, o.fmt.m);
        fputs(",\"V\":", file); matrix_json(file, r->terms[t].f[1], o.fmt.m, o.fmt.p);
        fputs(",\"W\":", file); matrix_json(file, r->terms[t].f[2], o.fmt.n, o.fmt.p);
        fprintf(file, "}%s\n", t + 1 < r->rank ? "," : "");
    }
    fprintf(file, "  ],\n  \"meta\":{\"tool\":\"fg-hybrid 1.0\",\"seed\":%" PRIu64
            ",\"target\":%d,\"reached\":%s,\"success\":%s,\"reached_rank\":%d,"
            "\"flips\":%" PRIu64 ",\"steps_total\":%" PRIu64 ",\"seconds\":%.9f,"
            "\"max_flips\":%" PRIu64 ",\"plus_after\":%" PRIu64 ",\"time_limit\":%.9f,"
            "\"reductions\":%" PRIu64 ",\"plus\":%" PRIu64 ",\"zero_drops\":%" PRIu64
            ",\"invariant_checks\":%" PRIu64 ",\"path_resets\":%" PRIu64
            ",\"path_limit\":%" PRIu64 ",\"check_every\":%" PRIu64 ",",
            o.seed, o.target, r->rank <= o.target ? "true" : "false",
            r->rank <= o.target ? "true" : "false", r->rank, r->flips, r->flips, r->seconds,
            o.max_flips, o.plus_after, o.time_limit, r->reductions, r->plus, r->zero_drops,
            r->checks, r->resets, o.path_limit, o.check_every);
    fprintf(file, "\"restart_after\":%" PRIu64 ",\"restarts\":%" PRIu64
            ",\"plus_max\":%d,\"isolated_escapes\":%" PRIu64 ",\"dead_end\":%s,\"history\":[",
            o.restart_after, r->restarts, o.plus_max, r->isolated, r->dead_end ? "true" : "false");
    for (int h = 0; h < r->nhistory; ++h)
        fprintf(file, "%s{\"rank\":%d,\"flips\":%" PRIu64 ",\"seconds\":%.9f}",
                h ? "," : "", r->history[h].rank, r->history[h].flips, r->history[h].seconds);
    fputs("],\"argv\":[", file);
    for (int i = 1; i < o.argc; ++i) {
        if (i > 1) fputc(',', file);
        json_string(file, o.argv[i]);
    }
    fputs("],\"git_commit\":", file);
    char commit[64] = "";
    FILE *git = popen("git rev-parse --short HEAD 2>/dev/null", "r");
    if (git) {
        if (fgets(commit, sizeof(commit), git)) commit[strcspn(commit, "\r\n")] = 0;
        pclose(git);
    }
    json_string(file, commit);
    fputs(",\"init\":", file);
    if (o.init) json_string(file, o.init); else fputs("null", file);
    fputs(",\"method\":\"flip graph over F2 (Kauers-Moosbauer), plus transitions (Arai-Ichikawa-Hukushima)\"}\n}\n", file);
    bool failed = ferror(file);
    if (fclose(file)) failed = true;
    if (failed) { fprintf(stderr, "fg: could not write output JSON\n"); exit(3); }
}

static Format format(int n, int m, int p) {
    return (Format){n, m, p, {n*m, m*p, n*p}};
}

static int selftest(void) {
    double start = now();
    Term terms[CAP];
    Format f = format(2, 2, 2);
    int rank = standard(f, terms), corruptions = 0;
    if (!check_terms(f, terms, rank)) die("selftest: standard rejected");
    for (int t = 0; t < rank; ++t) for (int q = 0; q < 3; ++q)
        for (int bit = 0; bit < f.bits[q]; ++bit) {
            terms[t].f[q] ^= UINT64_C(1) << bit;
            if (check_terms(f, terms, rank)) die("selftest: corruption accepted");
            terms[t].f[q] ^= UINT64_C(1) << bit;
            ++corruptions;
        }
    printf("[1] standard <2,2,2> accepted; all %d single-bit corruptions rejected\n", corruptions);

    Walker *w = calloc(1, sizeof(*w));
    if (!w) die("out of memory");
    f = format(3, 3, 3);
    rank = standard(f, terms);
    w->rng = 1;
    load_terms(w, terms, rank);
    for (uint64_t i = 1; i <= UINT64_C(1000000); ++i) {
        if (!random_flip(w)) {
            if (!plus_transition(w) || !random_flip(w)) die("selftest: no flip");
        }
        /* First 3000 moves also check before reductions, exposing cancellations. */
        if (i <= 3000 && !check_walker(f, w)) die("selftest: flip invariant");
        reduce_dirty(w);
        if (i % 500 == 0 && w->rank <= 28) {
            if (plus_transition(w) && !check_walker(f, w)) die("selftest: plus invariant");
        }
        if (i <= 3000 || i % CHECK_EVERY == 0) {
            if (!check_walker(f, w)) die("selftest: walk invariant");
            check_buckets(w);
        }
    }
    if (w->flips < UINT64_C(1000000) || !w->plus || !w->reductions)
        die("selftest: missing move coverage");
    printf("[2] <3,3,3>: %" PRIu64 " flips, %" PRIu64 " reductions, %" PRIu64
           " plus; full invariant and buckets every 10000 flips: OK\n",
           w->flips, w->reductions, w->plus);
    free(w);

    Options o = {.fmt = format(2,2,2), .target = 7, .seed = 1,
        .max_flips = 200000, .plus_after = 5000, .time_limit = -1, .quiet = true};
    Result r = search(o);
    if (r.rank != 7 || !check_terms(o.fmt, r.terms, r.rank)) die("selftest: rank 7 not found");
    printf("[3] <2,2,2>: rank 7 after %" PRIu64 " flips; full Brent invariant: OK\n", r.flips);
    /* Rectangular W layout and the bit-63 boundary. */
    Format formats[] = {format(1,1,1), format(2,3,4), format(3,3,4), format(8,8,8)};
    for (unsigned i = 0; i < sizeof(formats)/sizeof(formats[0]); ++i) {
        f = formats[i]; rank = standard(f, terms);
        if (!check_terms(f, terms, rank)) die("selftest: boundary format failed");
        terms[rank-1].f[2] ^= UINT64_C(1) << (f.bits[2]-1);
        if (check_terms(f, terms, rank)) die("selftest: boundary corruption accepted");
    }
    printf("[4] rectangular formats, singleton and 64-bit boundary: OK\n");
    for (int corrupt = 0; corrupt < 2; ++corrupt) {
        FILE *file = tmpfile();
        if (!file) die("selftest: tmpfile failed");
        fprintf(file, "{\"format\":[2,2,2],\"rank\":7,\"ring\":\"F2\",\"terms\":[");
        for (int t = 0; t < r.rank; ++t) {
            fprintf(file, "%s{\"U\":", t ? "," : "");
            matrix_json(file, r.terms[t].f[0] ^ (uint64_t)(corrupt && !t), 2, 2);
            fputs(",\"V\":", file); matrix_json(file, r.terms[t].f[1], 2, 2);
            fputs(",\"W\":", file); matrix_json(file, r.terms[t].f[2], 2, 2);
            fputc('}', file);
        }
        fputs("]}", file);
        rewind(file);
        int loaded_rank = 0;
        bool valid = read_init(file, o.fmt, terms, &loaded_rank);
        fclose(file);
        if (valid == (bool)corrupt || (valid && loaded_rank != 7))
            die("selftest: init validation failed");
    }
    printf("[5] --init reader: valid rank-7 JSON accepted; corrupted init rejected: OK\n");
    o.target = 0; o.max_flips = 1000; o.restart_after = 200;
    o.path_limit = 0; o.check_every = 100; o.plus_max = 1;
    r = search(o);
    if (!r.restarts || r.rank != 7 || r.flips != 1000 || !check_terms(o.fmt, r.terms, r.rank))
        die("selftest: restart failed to retain best scheme");
    printf("[6] %" PRIu64 " restarts, %" PRIu64 " path resets; global rank 7 retained after %" PRIu64
           " flips: OK\n", r.restarts, r.resets, r.flips);
    printf("selftest PASSED in %.3fs\n", now() - start);
    return 0;
}

static uint64_t parse_uint(const char *s) {
    if (!*s) usage_error("empty integer argument");
    for (const char *p = s; *p; ++p) if (*p < '0' || *p > '9') usage_error("expected unsigned decimal integer");
    errno = 0;
    char *end;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno || *end || v > UINT64_MAX) usage_error("integer argument out of range");
    return (uint64_t)v;
}

static void usage(void) {
    puts("Usage: fg --format N M P --target R --seed S [--time-limit SEC]\n"
         "          [--max-flips F] [--plus-after K] [--plus-max D] [--restart-after N]\n"
         "          [--path-limit L] [--check-every C] [--init FILE.json] [--out FILE.json] [--quiet]\n"
         "       fg --selftest\n"
         "Factor matrices: at most 64 entries. Defaults: plus-after=5000, plus-max=1,\n"
         "restart-after=0, path-limit=1000000, check-every=10000; unlimited budgets.\n"
         "Zero disables the corresponding limit; dead ends escape by plus or restart.\n"
         "Output always contains the best scheme, with meta.reached.\n"
         "Exit: 0 normal finish, 2 invalid arguments/init, 3 output error, 4 invariant failure.");
}

int main(int argc, char **argv) {
    Options o = {.plus_after = 5000, .plus_max = 1, .path_limit = PATH_LIMIT,
        .check_every = CHECK_EVERY, .argc = argc, .argv = argv};
    bool have_format = false, have_target = false, have_seed = false;
    if (argc == 2 && !strcmp(argv[1], "--selftest")) return selftest();
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) { usage(); return 0; }
    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "--quiet")) { o.quiet = true; continue; }
        if (!strcmp(arg, "--format")) {
            if (i + 3 >= argc) usage_error("--format requires N M P");
            uint64_t dims[3];
            for (int q = 0; q < 3; ++q) {
                dims[q] = parse_uint(argv[++i]);
                if (dims[q] < 1 || dims[q] > 64) usage_error("dimensions must be in 1..64");
            }
            if (dims[0]*dims[1] > 64 || dims[1]*dims[2] > 64 || dims[0]*dims[2] > 64)
                usage_error("each factor matrix must have at most 64 entries");
            o.fmt = format((int)dims[0], (int)dims[1], (int)dims[2]);
            have_format = true;
            continue;
        }
        if (i + 1 >= argc) usage_error("missing option argument (see --help)");
        const char *value = argv[++i];
        if (!strcmp(arg, "--target")) {
            uint64_t target = parse_uint(value);
            if (target > 512) usage_error("target must be in 0..512");
            o.target = (int)target; have_target = true;
        } else if (!strcmp(arg, "--seed")) {
            o.seed = parse_uint(value); have_seed = true;
        } else if (!strcmp(arg, "--max-flips")) o.max_flips = parse_uint(value);
        else if (!strcmp(arg, "--plus-after")) o.plus_after = parse_uint(value);
        else if (!strcmp(arg, "--restart-after")) o.restart_after = parse_uint(value);
        else if (!strcmp(arg, "--path-limit")) o.path_limit = parse_uint(value);
        else if (!strcmp(arg, "--check-every")) o.check_every = parse_uint(value);
        else if (!strcmp(arg, "--plus-max")) {
            uint64_t v = parse_uint(value);
            if (v > INT32_MAX) usage_error("plus-max too large");
            o.plus_max = v ? (int)v : 1;
        }
        else if (!strcmp(arg, "--init")) o.init = value;
        else if (!strcmp(arg, "--out")) o.out = value;
        else if (!strcmp(arg, "--time-limit")) {
            errno = 0; char *end;
            o.time_limit = strtod(value, &end);
            if (errno || end == value || *end || !isfinite(o.time_limit) || o.time_limit < 0)
                usage_error("time limit must be a finite nonnegative number");
        } else usage_error("unknown option (see --help)");
    }
    if (!have_format || !have_target || !have_seed) { usage(); return 2; }
    Result result = search(o);
    if (o.out) write_json(o, &result);
    printf("RESULT format=%dx%dx%d rank=%d target=%d reached=%d flips=%" PRIu64 " seconds=%.9f\n",
           o.fmt.n, o.fmt.m, o.fmt.p, result.rank, o.target, result.rank <= o.target,
           result.flips, result.seconds);
    return 0;
}
