/* Orbit search and fixed-space presets. Bit i is coordinate i; BBL companions.
 * Pair counts are half of the DDT. Every unordered assigned pair is inserted
 * exactly once. Rejected orbit assignments undo both pairs and table entries.
 * Output stabilizers plus optional two-sided, prefix-certified lex pruning.
 */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NMAX 256
#define GMAX 181440
static int n = 8, N, cls = 22, du = 2, sym = 2, randomize, all, info;
static int A[256], B[256], reps[256], lens[256], nr, oid[256], blen[256];
static int F[256], used[256], xs[256], nx, trail[32768], nt;
static unsigned char ddt[65536], group[GMAX][256];
static int ng, active[257][GMAX], na[257];
static int two_sided, c23, sigma_map[256], projection[256];
static int input_group[256][256], ni;
/* Restrictions of GL(3,4) to the first GF4 plane, modulo scalar A.
 * Each row is checked as soon as all five of its images have been assigned. */
static unsigned char plane_maps[2520][5];
static int plane_semi[2520], plane_next[2520], plane_head[257], nplanes;
static uint64_t symmetry_checks, symmetry_rejects;
static uint64_t seed = 1, rng, nodes, attempts, solutions, maxnodes, probes;
static double seconds = 1200, start;
static int stopped, maxdepth, prefix[256], nprefix, split_depth;
static int hint[256], nhint;
static int fixed[256], nfixed, preset_points, quotient_order, grouped_order, span_order;
static const char *ablocks, *bblocks, *acols, *bcols;
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}
static void die(const char *s) {
  fprintf(stderr, "%s\n", s);
  exit(2);
}
static uint64_t next64(void) {
  uint64_t z = (rng += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}
static int pick(int k) {
  uint64_t x, lim = -((uint64_t)k) % (uint64_t)k;
  do {
    x = next64();
  } while (x < lim);
  return x % k;
}
static int parse(const char *s, int *out) {
  char *p = strdup(s), *q = p, *tok;
  int k = 0;
  if (!p)
    die("allocation");
  while ((tok = strsep(&q, ","))) {
    char *e;
    long x = strtol(tok, &e, 0);
    if (!*tok || *e || x < 0 || x > 65535 || k == 256)
      die("bad list");
    out[k++] = x;
  }
  free(p);
  return k;
}
static int lin(const int *c, int x) {
  int y = 0;
  for (int j = 0; j < n; j++)
    if (x >> j & 1)
      y ^= c[j];
  return y;
}
static void matrix(int *m, const char *blocks, const char *cols) {
  int c[256] = {0}, p[256], k = 0;
  if (cols) {
    if (parse(cols, c) != n)
      die("need n columns");
  } else {
    int t = parse(blocks, p);
    for (int i = 0; i < t; i++) {
      if (p[i] < 3)
        die("invalid companion polynomial");
      int d = 31 - __builtin_clz((unsigned)p[i]);
      if (d < 1 || !(p[i] & 1) || k + d > n)
        die("invalid companion blocks");
      for (int j = 0; j < d; j++)
        c[k + j] = (j + 1 < d ? 1 << (j + 1) : p[i] ^ (1 << d)) << k;
      k += d;
    }
    if (k != n)
      die("block degrees must sum to n");
  }
  int seen[256] = {0};
  for (int x = 0; x < N; x++) {
    m[x] = lin(c, x);
    if (m[x] < 0 || m[x] >= N || seen[m[x]]++)
      die("matrix is not invertible");
  }
}
static void defaults(void) {
  if (ablocks || acols) {
    if (!bblocks && !bcols) {
      bblocks = ablocks;
      bcols = acols;
    }
    return;
  }
  if (n == 6)
    switch (cls) {
    case 1:
      ablocks = "0x4d";
      bblocks = "0x7b";
      break;
    case 2:
      ablocks = "0x6f";
      bblocks = "0x7b";
      break;
    case 3:
      ablocks = "0x71";
      bblocks = "0x7b";
      break;
    case 5:
      ablocks = bblocks = "0x7f";
      break;
    case 14:
      ablocks = bblocks = "5,5,5";
      break;
    case 15:
      ablocks = bblocks = "7,7,7";
      break;
    default:
      die("unsupported built-in n=6 class");
    }
  else if (n == 8)
    switch (cls) {
    case 2:
      ablocks = bblocks = "0x1d7";
      break;
    case 22:
      ablocks = bblocks = "0x1f,0x1f";
      break;
    case 30:
      ablocks = bblocks = "3,3,5,5,5";
      break;
    default:
      die("unsupported built-in n=8 class");
    }
  else
    die("use --a-blocks or --a-cols for this dimension");
}
static void addgroup(const int *c) {
  int seen[256] = {0}, t[256];
  for (int x = 0; x < N; x++) {
    t[x] = lin(c, x);
    if (t[x] >= N || seen[t[x]]++)
      return;
  }
  for (int x = 0; x < N; x++)
    if (t[B[x]] != B[t[x]])
      die("noncommuting symmetry");
  if (ng == GMAX)
    die("group overflow");
  for (int x = 0; x < N; x++)
    group[ng][x] = t[x];
  ng++;
}
static int mul16(int a, int b) {
  int r = 0;
  while (b) {
    if (b & 1)
      r ^= a;
    b >>= 1;
    a <<= 1;
    if (a & 16)
      a ^= 31;
  }
  return r;
}
static int matches(const char *blocks) {
  int t[256];
  matrix(t, blocks, NULL);
  return !memcmp(t, B, N * sizeof(int));
}
/* Exact restriction kernel: enumerate I+X for all XA=AX, X|Fix(A)=0.
 * Binary elimination yields the whole algebra kernel, not random generators.
 * For the n=7 targets the nullities are 4, 8, 18 (15,180,181440 units).
 */
static void restriction_kernel(void) {
  int fb[8], nf = 0, piv[8] = {0}, c[256];
  for (int x = 1; x < N; x++) {
    if (B[x] != x)
      continue;
    int v = x;
    while (v) {
      int h = 31 - __builtin_clz((unsigned)v);
      if (piv[h])
        v ^= piv[h];
      else {
        piv[h] = v;
        fb[nf++] = x;
        break;
      }
    }
  }
  __uint128_t images[128] = {0};
  uint64_t combinations[128] = {0}, kernel[64];
  int nk = 0;
  for (int bit = 0; bit < n*n; bit++) {
    memset(c, 0, sizeof c);
    c[bit/n] = 1 << (bit%n);
    __uint128_t v = 0;
    for (int j = 0; j < n; j++)
      v |= (__uint128_t)(lin(c, B[1 << j]) ^ B[c[j]]) << (n*j);
    for (int j = 0; j < nf; j++)
      v |= (__uint128_t)lin(c, fb[j]) << (n*(n+j));
    uint64_t combination = UINT64_C(1) << bit;
    for (int h = n*(n+nf)-1; h >= 0; h--) {
      if (!(v >> h & 1))
        continue;
      if (images[h]) {
        v ^= images[h];
        combination ^= combinations[h];
      } else {
        images[h] = v;
        combinations[h] = combination;
        break;
      }
    }
    if (!v)
      kernel[nk++] = combination;
  }
  if (nk > 18)
    die("restriction kernel enumeration exceeds dimension 18");
  uint64_t packed = 0;
  for (unsigned i = 0; i < (1U << nk); i++) {
    if (i)
      packed ^= kernel[__builtin_ctz(i)]; /* Gray code */
    for (int j = 0; j < n; j++)
      c[j] = (1 << j) ^ ((packed >> (n*j)) & (N-1));
    addgroup(c);
  }
}
static void makegroup(void) {
  int c[256];
  if (sym == 0) {
    for (int j = 0; j < n; j++)
      c[j] = 1 << j;
    addgroup(c);
  } else if (sym == 3 && ((n == 6 && matches("5,5,5")) ||
                          (n == 8 && matches("3,3,5,5,5")))) {
    /* Restriction kernel: u_i and t_l fixed; v_j -> v_j+Q_ij u_i+R_lj t_l.
     * Q has 9 arbitrary bits, R has 3*(n-6). All such maps are invertible. */
    int offset = n - 6;
    for (int bits = 0; bits < (1 << (9 + 3 * offset)); bits++) {
      for (int j = 0; j < n; j++)
        c[j] = 1 << j;
      for (int j = 0; j < 3; j++) {
        int delta = 0;
        for (int i = 0; i < 3; i++)
          if (bits >> (3 * j + i) & 1)
            delta ^= 3 << (offset + 2 * i);
        for (int i = 0; i < offset; i++)
          if (bits >> (9 + offset * j + i) & 1)
            delta ^= 1 << i;
        c[offset + 2 * j] ^= delta;
        c[offset + 2 * j + 1] ^= delta;
      }
      addgroup(c);
    }
  } else if (sym == 3 && n == 7) {
    restriction_kernel();
  } else if (sym == 3) {
    die("symmetry 3 requires n=6 class 14 or n=8 class 30 matrices");
  } else if (sym == 2 && n == 8 && matches("31,31")) {
    for (int a = 0; a < 16; a++)
      for (int b = 0; b < 16; b++)
        for (int c0 = 0; c0 < 16; c0++)
          for (int d = 0; d < 16; d++) {
            if (mul16(a, d) == mul16(b, c0))
              continue;
            for (int j = 0; j < 4; j++) {
              c[j] = mul16(a, 1 << j) | (mul16(c0, 1 << j) << 4);
              c[j + 4] = mul16(b, 1 << j) | (mul16(d, 1 << j) << 4);
            }
            addgroup(c);
          }
  } else if (sym == 2 && n == 8 && matches("3,3,5,5,5")) {
    for (int u = 1; u < 4; u++)
      for (int v = 1; v < 4; v++)
        if (u != v)
          for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
              if (i != j)
                for (int sw = 0; sw < 8; sw++) {
                  int perm[3] = {i, j, 3 - i - j};
                  c[0] = u;
                  c[1] = v;
                  for (int k = 0; k < 3; k++)
                    for (int b = 0; b < 2; b++)
                      c[2 + 2 * k + b] =
                          1 << (2 + 2 * perm[k] + (b ^ ((sw >> k) & 1)));
                  addgroup(c);
                }
  } else if (sym == 1 && n == 8 && matches("31,31")) {
    for (int a = 1; a < 16; a++) {
      for (int j = 0; j < 4; j++) {
        c[j] = mul16(a, 1 << j);
        c[j + 4] = c[j] << 4;
      }
      addgroup(c);
    }
  } else if (sym == 1) {
    for (int j = 0; j < n; j++)
      c[j] = 1 << j;
    do {
      addgroup(c);
      for (int j = 0; j < n; j++)
        c[j] = B[c[j]];
    } while (c[0] != 1 || ({
               int ok = 1;
               for (int j = 0; j < n; j++)
                 if (c[j] != (1 << j))
                   ok = 0;
               !ok;
             }));
  } else {
    for (int bits = 0; bits < N; bits++) {
      for (int j = 0; j < n; j++) {
        int x = 1 << j;
        c[j] = 0;
        for (int k = 0; k < n; k++) {
          if (bits >> k & 1)
            c[j] ^= x;
          x = B[x];
        }
      }
      int duplicate = 0;
      for (int g = 0; g < ng; g++) {
        int eq = 1;
        for (int j = 0; j < n; j++)
          if (group[g][1 << j] != c[j])
            eq = 0;
        if (eq) {
          duplicate = 1;
          break;
        }
      }
      if (!duplicate)
        addgroup(c);
    }
  }
  if (!ng)
    die("empty group");
  na[0] = ng;
  for (int g = 0; g < ng; g++)
    active[0][g] = g;
}
static int orbit_key(int x) {
  int key = N, y = x;
  do {
    int delta = y ^ A[y];
    if (delta < key)
      key = delta;
    y = A[y];
  } while (y != x);
  return key;
}
static int orbit_rank(int x) {
  int piv[8] = {0}, rank = 0, y = x;
  do {
    int v = y;
    while (v) {
      int h = 31 - __builtin_clz((unsigned)v);
      if (piv[h])
        v ^= piv[h];
      else {
        piv[h] = v;
        rank++;
        break;
      }
    }
    y = A[y];
  } while (y != x);
  return rank;
}
static int before(int r, int l, int previous, int previous_length) {
  if (l != previous_length)
    return l < previous_length;
  if (span_order && orbit_rank(r) != orbit_rank(previous))
    return orbit_rank(r) < orbit_rank(previous);
  return (quotient_order || grouped_order) && orbit_key(r) < orbit_key(previous);
}
static void setup(void) {
  N = 1 << n;
  defaults();
  matrix(A, ablocks, acols);
  matrix(B, bblocks, bcols);
  makegroup();
  int seen[256] = {0};
  for (int x = 1; x < N; x++)
    if (!seen[x]) {
      int y = x, l = 0;
      do {
        seen[y] = 1;
        y = A[y];
        l++;
      } while (y != x);
      reps[nr] = x;
      lens[nr++] = l;
    }
  /* Fixed-point restriction first, then increasing cycle length and
   * representative. */
  for (int i = 1; i < nr; i++) {
    int r = reps[i], l = lens[i], j = i;
    while (j && before(r, l, reps[j-1], lens[j-1])) {
      reps[j] = reps[j - 1];
      lens[j] = lens[j - 1];
      j--;
    }
    reps[j] = r;
    lens[j] = l;
  }
  memset(seen, 0, sizeof seen);
  int id = 0;
  for (int x = 0; x < N; x++)
    if (!seen[x]) {
      int y = x, l = 0;
      do {
        seen[y] = 1;
        oid[y] = id;
        y = B[y];
        l++;
      } while (y != x);
      y = x;
      do {
        blen[y] = l;
        y = B[y];
      } while (y != x);
      id++;
    }
  for (int x = 0; x < N; x++)
    F[x] = -1;
  F[0] = 0;
  xs[nx++] = 0;
  used[oid[0]] = 1;
}
static void undo(int mark, int count) {
  while (nt > mark)
    ddt[trail[--nt]]--;
  while (nx > count)
    F[xs[--nx]] = -1;
}
static int put(int d, int y) {
  int mark = nt, count = nx, x = reps[d], v = y;
  for (int k = 0; k < lens[d]; k++, x = A[x], v = B[v]) {
    for (int j = 0; j < nx; j++) {
      int z = xs[j], key = ((x ^ z) << 8) | (v ^ F[z]);
      if (ddt[key] >= du / 2) {
        undo(mark, count);
        return 0;
      }
      ddt[key]++;
      trail[nt++] = key;
    }
    xs[nx++] = x;
    F[x] = v;
  }
  used[oid[y]] = 1;
  return 1;
}
static int canonical(int d, int y) {
  for (int k = 0; k < na[d]; k++)
    if (group[active[d][k]][y] < y)
      return 0;
  return 1;
}
static void descend(int d, int y) {
  na[d + 1] = 0;
  for (int k = 0; k < na[d]; k++) {
    int g = active[d][k];
    if (group[g][y] == y)
      active[d + 1][na[d + 1]++] = g;
  }
}
/* Presets are constraints, not canonical choices. Keep only symmetries that
 * fix every preset output, and then restart the orbit depth at zero. */
static void preset(void) {
  if (!nfixed)
    return;
  int count = 1;
  while (count <= nr && lens[count - 1] == 1)
    count++;
  if (nfixed != count || fixed[0] != 0)
    die("fixed values must cover all fixed points, starting with F(0)=0");
  int bound = du;
  du = 2; /* The supplied fixed restriction must itself be APN. */
  for (int d = 0; d < count - 1; d++) {
    int y = fixed[d + 1];
    if (y < 1 || y >= N || blen[y] != 1 || used[oid[y]] || !put(d, y))
      die("invalid fixed permutation or differential bound");
    descend(d, y);
  }
  du = bound;
  preset_points = count;
  na[0] = na[count - 1];
  memmove(active[0], active[count - 1], na[0] * sizeof(int));
  nr -= count - 1;
  memmove(reps, reps + count - 1, nr * sizeof(int));
  memmove(lens, lens + count - 1, nr * sizeof(int));
}
/* For this semisimple module, an isomorphism of GF4 subspaces extends to
 * GL(3,4). Greedily map a new GF4 basis vector to the smallest available
 * vector with the same fixed projection. Dependencies then have forced images.
 * Compare with the existing output-normalized prefix, stopping at first diff. */
static int plane_smaller(const unsigned char *images, int semi) {
  int domain[64] = {0}, range[64] = {0}, size = 1;
  int mapped[128], in_range[128] = {0};
  for (int x = 0; x < N; x++) mapped[x] = -1;
  mapped[0] = 0;
  in_range[0] = 1;
  for (int j = 0; j < 5; j++) {
    int v = F[images[j]];
    if (semi) v = sigma_map[v];
    int t = projection[v], w = v ^ t, z = mapped[w];
    if (z < 0) {
      for (z = 0; z < N; z++)
        if (projection[z] == t && !in_range[z ^ t]) break;
      z ^= t;
      int aw = A[w], az = A[z], old = size;
      for (int k = 1; k < 4; k++) {
        int dw = k == 1 ? w : k == 2 ? aw : w ^ aw;
        int dz = k == 1 ? z : k == 2 ? az : z ^ az;
        for (int i = 0; i < old; i++) {
          domain[size] = domain[i] ^ dw;
          range[size] = range[i] ^ dz;
          mapped[domain[size]] = range[size];
          in_range[range[size]] = 1;
          size++;
        }
      }
    }
    int value = z ^ t;
    if (value != F[reps[j]]) return value < F[reps[j]];
  }
  return 0;
}
static void setup_input_symmetry(void) {
  for (int d = 0; d <= nr; d++) plane_head[d] = -1;
  if (!two_sided) return;
  c23 = n == 7 && sym == 3 && matches("7,7,9") &&
        !memcmp(A, B, N * sizeof(int)) && nfixed == 2 &&
        fixed[0] == 0 && fixed[1] == 112 && span_order && grouped_order;
  if (c23) {
    const int expected[5] = {1,4,5,6,7};
    if (memcmp(reps, expected, sizeof expected)) die("unexpected plane order");
    int b[7] = {1,2,4,8,48,80,112};
    int sb[7] = {1,3,4,12,48,96,112};
    for (int x = 0; x < N; x++) sigma_map[lin(b,x)] = lin(sb,x);
    int depth[128] = {0};
    for (int x = 0; x < N; x++) {
      projection[x] = x ^ A[x] ^ A[A[x]];
      if (sigma_map[A[sigma_map[x]]] != A[A[x]]) die("bad Frobenius");
    }
    for (int d = 0; d < nr; d++) {
      int x = reps[d];
      for (int j = 0; j < lens[d]; j++, x = A[x]) depth[x] = d+1;
    }
    for (int p = 1; p < N; p++) {
      if (projection[p] || p > A[p] || p > A[A[p]]) continue;
      for (int q = 1; q < N; q++) {
        if (projection[q] || q == p || q == A[p] || q == A[A[p]]) continue;
        for (int semi = 0; semi < 2; semi++) {
          int ap = semi ? A[A[p]] : A[p];
          int images[5] = {p,q,p^q,ap^q,p^ap^q}, end = 5;
          if (nplanes == 2520) die("plane map overflow");
          for (int j = 0; j < 5; j++) {
            plane_maps[nplanes][j] = images[j];
            if (depth[images[j]] > end) end = depth[images[j]];
          }
          plane_semi[nplanes] = semi;
          plane_next[nplanes] = plane_head[end];
          plane_head[end] = nplanes++;
        }
      }
    }
    if (nplanes != 2520) die("wrong plane map count");
  } else {
    /* Generic, small control groups: all invertible polynomials in A.
     * They commute with A even when A != B. Check only complete leaves. */
    for (int bits = 0; bits < N; bits++) {
      int m[256], seen[256] = {0}, ok = 1;
      for (int x = 0; x < N; x++) {
        int y = x, z = 0;
        for (int j = 0; j < n; j++, y = A[y]) if (bits >> j & 1) z ^= y;
        m[x] = z;
        if (seen[z]++) ok = 0;
      }
      for (int g = 0; g < ni; g++) if (!memcmp(m,input_group[g],N*sizeof(int))) ok=0;
      /* Preserve every fixed preset input pointwise. */
      for (int x = 0; x < N; x++) if (F[x] >= 0 && m[x] != x) ok=0;
      if (ok) memcpy(input_group[ni++],m,N*sizeof(int));
    }
    if (!ni) die("empty input group");
  }
}
static int input_canonical(int depth) {
  if (!two_sided) return 1;
  if (c23) {
    for (int k = plane_head[depth]; k >= 0; k = plane_next[k]) {
      symmetry_checks++;
      if (plane_smaller(plane_maps[k],plane_semi[k])) {
        symmetry_rejects++;
        return 0;
      }
    }
  } else if (depth == nr) {
    for (int r = 0; r < ni; r++)
      for (int k = 0; k < na[0]; k++) {
        int g = active[0][k];
        symmetry_checks++;
        for (int j = 0; j < nr; j++) {
          int value = group[g][F[input_group[r][reps[j]]]];
          if (value > F[reps[j]]) break;
          if (value < F[reps[j]]) { symmetry_rejects++; return 0; }
        }
      }
  }
  return 1;
}
/* Insert a whole orbit and apply exactly the same acceptance predicate in
 * DFS, probes, and prefix replay. A symmetry rejection must undo used too. */
static int accept(int d, int y) {
  int mark = nt, count = nx;
  if (!put(d,y)) return 0;
  if (input_canonical(d+1)) return 1;
  undo(mark,count);
  used[oid[y]] = 0;
  return 0;
}
static int expired(void) {
  if ((attempts & 1023) == 0 && now() - start >= seconds)
    stopped = 1;
  return stopped;
}
static void solution(void) {
  solutions++;
  printf("{\"type\":\"solution\",\"table\":[");
  for (int x = 0; x < N; x++)
    printf("%s%d", x ? "," : "", F[x]);
  puts("]}");
  fflush(stdout);
}
static void dfs(int d) {
  if (stopped)
    return;
  if (maxnodes && nodes >= maxnodes) {
    stopped = 1;
    return;
  }
  nodes++;
  if (d > maxdepth)
    maxdepth = d;
  if (split_depth && d == split_depth) {
    printf("{\"type\":\"prefix\",\"prefix\":[");
    for (int j = 0; j < d; j++) printf("%s%d", j ? "," : "", F[reps[j]]);
    puts("]}");
    return;
  }
  if (d == nr) {
    solution();
    if (!all || (n == 8 && du == 2))
      stopped = 1;
    return;
  }
  int candidates[256], nc = 0;
  for (int y = 1; y < N; y++)
    if (!used[oid[y]] && blen[y] == lens[d] && canonical(d, y))
      candidates[nc++] = y;
  if (randomize)
    for (int i = nc - 1; i > 0; i--) {
      int j = pick(i + 1), t = candidates[i];
      candidates[i] = candidates[j];
      candidates[j] = t;
    }
  /* Hints only change visit order; every candidate still passes all checks. */
  if (nhint)
    for (int i = 0; i < nc; i++)
      if (candidates[i] == hint[reps[d]]) {
        int t = candidates[0];
        candidates[0] = candidates[i];
        candidates[i] = t;
        break;
      }
  for (int i = 0; i < nc && !stopped; i++) {
    int y = candidates[i], mark = nt, count = nx;
    attempts++;
    if (expired())
      break;
    if (!accept(d, y))
      continue;
    descend(d, y);
    dfs(d + 1);
    undo(mark, count);
    used[oid[y]] = 0;
  }
}
static void probe(int base, uint64_t p) {
  int rootmark = nt, rootcount = nx, path[256], depth = base;
  long double weight = 1, total = 1;
  for (int d = base; d < nr && !stopped; d++) {
    int choices[256], nc = 0;
    for (int y = 1; y < N; y++)
      if (!used[oid[y]] && blen[y] == lens[d] && canonical(d, y)) {
        int mark = nt, count = nx;
        attempts++;
        if (expired())
          break;
        if (accept(d, y)) {
          choices[nc++] = y;
          undo(mark, count);
          used[oid[y]] = 0;
        }
      }
    if (stopped || !nc)
      break;
    weight *= nc;
    total += weight;
    int y = choices[pick(nc)];
    if (!accept(d, y))
      die("probe restore failed");
    path[depth++] = y;
    descend(d, y);
  }
  if (!stopped) {
    if (depth == nr) {
      solution();
      if (n == 8 && du == 2)
        stopped = 1;
    }
    printf("{\"type\":\"probe\",\"probe\":%" PRIu64
           ",\"log10_nodes\":%.12Lf,\"depth\":%d}\n",
           p, log10l(total), depth);
  }
  for (int d = base; d < depth; d++)
    used[oid[path[d]]] = 0;
  undo(rootmark, rootcount);
}
static void array(const char *key, int *a, int k) {
  printf("\"%s\":[", key);
  for (int i = 0; i < k; i++)
    printf("%s%d", i ? "," : "", a[i]);
  printf("]");
}
int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    const char *s = argv[i];
    if (!strcmp(s, "--random")) {
      randomize = 1;
      continue;
    }
    if (!strcmp(s, "--quotient-order")) {
      quotient_order = 1;
      continue;
    }
    if (!strcmp(s, "--grouped-order")) {
      grouped_order = 1;
      continue;
    }
    if (!strcmp(s, "--span-order")) {
      span_order = 1;
      continue;
    }
    if (!strcmp(s, "--two-sided")) {
      two_sided = 1;
      continue;
    }
    if (!strcmp(s, "--all")) {
      all = 1;
      continue;
    }
    if (!strcmp(s, "--info")) {
      info = 1;
      continue;
    }
    if (!strcmp(s, "--help")) {
      puts("--n N --class C | --a-blocks polys [--b-blocks polys] | --a-cols "
           "columns [--b-cols columns]\n--du 2|4 --sym 0|1|2|3 --seed S --random "
           "--max-nodes N --max-seconds S --prefix y,... --split-depth D --probes N --hint "
           "table,... --fixed-values y0,... --quotient-order --grouped-order --span-order --two-sided --all "
           "--info\n0 node limit means unlimited; at most 1200 seconds per "
           "run. First solution stops DFS unless --all. Prefix uses "
           "orbit-representative output values, after F(0)=0 and any fixed "
           "preset. Fixed values use increasing fixed-point input order. "
           "Symmetry 3 is the restriction kernel for classes 6/14, 8/30, and n=7 (algebra nullity <=18). "
           "Any n=8 DU=2 solution stops even with --all.");
      return 0;
    }
    if (++i == argc)
      die("missing option value");
    const char *v = argv[i];
    if (!strcmp(s, "--n"))
      n = atoi(v);
    else if (!strcmp(s, "--class"))
      cls = atoi(v);
    else if (!strcmp(s, "--du"))
      du = atoi(v);
    else if (!strcmp(s, "--sym"))
      sym = atoi(v);
    else if (!strcmp(s, "--seed"))
      seed = strtoull(v, NULL, 0);
    else if (!strcmp(s, "--max-nodes"))
      maxnodes = strtoull(v, NULL, 0);
    else if (!strcmp(s, "--max-seconds"))
      seconds = atof(v);
    else if (!strcmp(s, "--split-depth"))
      split_depth = atoi(v);
    else if (!strcmp(s, "--probes"))
      probes = strtoull(v, NULL, 0);
    else if (!strcmp(s, "--prefix"))
      nprefix = parse(v, prefix);
    else if (!strcmp(s, "--hint"))
      nhint = parse(v, hint);
    else if (!strcmp(s, "--fixed-values"))
      nfixed = parse(v, fixed);
    else if (!strcmp(s, "--a-blocks"))
      ablocks = v;
    else if (!strcmp(s, "--b-blocks"))
      bblocks = v;
    else if (!strcmp(s, "--a-cols"))
      acols = v;
    else if (!strcmp(s, "--b-cols"))
      bcols = v;
    else
      die("unknown option");
  }
  if (n < 2 || n > 8 || sym < 0 || sym > 3 || du < 2 || du > 256 || du % 2 ||
      seconds <= 0 || seconds > 1200)
    die("invalid limits");
  rng = seed;
  setup();
  if (quotient_order) {
    for (int x = 0; x < N; x++)
      if (A[A[x]] != x)
        die("quotient order requires an involution A");
  }
  preset();
  setup_input_symmetry();
  if (split_depth && (split_depth <= nprefix || split_depth >= nr || probes))
    die("split depth must exceed prefix length and precede full depth; no probes");
  if (nhint) {
    if (nhint != N)
      die("hint must contain N values");
    for (int x = 0; x < N; x++)
      if (hint[x] >= N)
        die("hint value out of range");
    int best = active[0][0];
    for (int k = 1; k < na[0]; k++) {
      int g = active[0][k];
      for (int d = 0; d < nr; d++) {
        int x = hint[reps[d]];
        if (group[g][x] < group[best][x]) {
          best = g;
          break;
        }
        if (group[g][x] > group[best][x])
          break;
      }
    }
    for (int x = 0; x < N; x++)
      hint[x] = group[best][hint[x]];
  }
  printf("{\"type\":\"config\",\"n\":%d,\"class\":%d,\"du\":%d,\"sym\":%d,"
         "\"group_size\":%d,\"seed\":%" PRIu64
         ",\"random\":%d,\"max_nodes\":%" PRIu64
         ",\"max_seconds\":%.3f,\"orbits\":%d,",
         n, cls, du, sym, ng, seed, randomize, maxnodes, seconds, nr);
  array("A", A, N);
  printf(",");
  array("B", B, N);
  printf(",");
  array("representatives", reps, nr);
  printf(",");
  array("lengths", lens, nr);
  printf(",");
  array("prefix", prefix, nprefix);
  printf(",");
  array("hint", hint, nhint);
  printf(",\"preset_points\":%d,\"root_group_size\":%d,", preset_points, na[0]);
  array("fixed_values", fixed, nfixed);
  printf(",\"quotient_order\":%d", quotient_order);
  printf(",\"grouped_order\":%d", grouped_order);
  printf(",\"span_order\":%d", span_order);
  printf(",\"split_depth\":%d", split_depth);
  printf(",\"two_sided\":%d,\"plane_maps\":%d,\"input_group_size\":%d", two_sided,nplanes,ni);
  puts("}");
  fflush(stdout);
  if (info)
    return 0;
  if (nprefix > nr)
    die("prefix too long");
  for (int d = 0; d < nprefix; d++) {
    int y = prefix[d];
    if (y < 1 || y >= N || used[oid[y]] || blen[y] != lens[d] ||
        !canonical(d, y) || !accept(d, y))
      die("prefix is not in the pruned tree");
    descend(d, y);
  }
  start = now();
  uint64_t completed = 0;
  if (probes) {
    for (uint64_t p = 0; p < probes && !stopped; p++) {
      probe(nprefix, p);
      if (!stopped)
        completed++;
    }
  } else
    dfs(nprefix);
  double elapsed = now() - start;
  printf("{\"type\":\"summary\",\"nodes\":%" PRIu64 ",\"attempts\":%" PRIu64
         ",\"solutions\":%" PRIu64
         ",\"complete\":%s,\"partition_complete\":%s,\"probes_completed\":%" PRIu64
         ",\"max_depth\":%d,\"seconds\":%.6f,\"nodes_per_second\":%.3f,\"symmetry_checks\":%" PRIu64 ",\"symmetry_rejects\":%" PRIu64 "}\n",
         nodes, attempts, solutions, (!probes && !stopped && !split_depth) ? "true" : "false",
         (split_depth && !stopped) ? "true" : "false",
         completed, maxdepth, elapsed, elapsed ? nodes / elapsed : 0, symmetry_checks, symmetry_rejects);
  return 0;
}
