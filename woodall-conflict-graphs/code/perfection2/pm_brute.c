/* Independent brute-force decision of P_m.  Shares NO code with pm_sat.py:
 * no SAT solver, no learned clauses, no shared library.  It walks the entire
 * placement space (every g-block partition of Z_m, every tail profile for every
 * arc) and, for each complete placement, runs the exact test:
 *
 *   (A) tau(H_m) >= 3   -- every nontrivial down-set of H_m has >= 3 arcs
 *                          leaving it;
 *   (B) no down-set of H_m has cut exactly 3 carrying two non-adjacent hole
 *       arcs.
 *
 * Pruning is by the single proven-necessary condition
 *     for every nonempty S contained in some tail,
 *     #{a : S subseteq T_a, cv_a cap S != 0} >= 3,
 * applied as a monotone completion bound (unassigned arcs can add at most one
 * each), so the INFEASIBLE verdict is sound.
 *
 * build:  cc -O3 -o pm_brute pm_brute.c
 * run:    ./pm_brute 5
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int M, FULL, NARC, NPART;
static int cv[16];          /* cross-vector of each arc  */
static int lab[16];         /* hole label, or -1 for a g-arc */
static int tail[16];
static long long leaves = 0, survivors = 0, feasible = 0;

static int adj(int i, int k)
{
    int d = ((i - k) % M + M) % M;
    return d == 1 || d == M - 1;
}

/* ---- exact check of one complete placement ---------------------------- */
static int exact_ok(void)
{
    int prof[32], np = 0, i, j, a;
    int head[16];
    for (a = 0; a < NARC; a++) head[a] = tail[a] & ~cv[a];
    for (a = 0; a < NARC; a++) {
        int e[2] = { tail[a], head[a] };
        for (i = 0; i < 2; i++) {
            for (j = 0; j < np; j++) if (prof[j] == e[i]) break;
            if (j == np) prof[np++] = e[i];
        }
    }
    int ti[16], hi[16];
    for (a = 0; a < NARC; a++) {
        for (j = 0; j < np; j++) {
            if (prof[j] == tail[a]) ti[a] = j;
            if (prof[j] == head[a]) hi[a] = j;
        }
    }
    /* weak connectivity (necessary for tau >= 3), keeps np small */
    int par[32];
    for (j = 0; j < np; j++) par[j] = j;
    for (a = 0; a < NARC; a++) {
        int x = ti[a], y = hi[a];
        while (par[x] != x) x = par[x];
        while (par[y] != y) y = par[y];
        if (x != y) par[x] = y;
    }
    int root = -1;
    for (j = 0; j < np; j++) {
        int x = j;
        while (par[x] != x) x = par[x];
        if (root < 0) root = x; else if (x != root) return 0;
    }
    if (np > 24) return 0;                    /* cannot happen once connected */
    long long mask, lim = 1LL << np;
    for (mask = 1; mask < lim - 1; mask++) {
        int cut = 0, hs[16], nh = 0, bad = 0;
        for (a = 0; a < NARC; a++) {
            int in_t = (mask >> ti[a]) & 1, in_h = (mask >> hi[a]) & 1;
            if (in_h && !in_t) { bad = 1; break; }      /* arc enters: not a down-set */
            if (in_t && !in_h) { if (cut < 16) hs[nh] = lab[a]; cut++;
                                 if (lab[a] >= 0) nh++; }
        }
        if (bad) continue;
        if (cut < 3) return 0;                          /* (A) fails */
        if (cut == 3) {
            for (i = 0; i < nh; i++)
                for (j = i + 1; j < nh; j++)
                    if (hs[i] >= 0 && hs[j] >= 0 && !adj(hs[i], hs[j]))
                        return 0;                       /* (B) fails */
        }
    }
    return 1;
}

/* ---- the necessary condition, evaluated on the complete placement ------ */
static int lattice_ok(void)
{
    int S, a, i, j;
    for (S = 1; S <= FULL; S++) {
        int seen = 0, cnt = 0, hs[16], nh = 0;
        for (a = 0; a < NARC; a++) {
            if ((tail[a] & S) != S) continue;
            seen = 1;
            if (cv[a] & S) {
                cnt++;
                if (lab[a] >= 0) hs[nh++] = lab[a];
            }
        }
        if (!seen) continue;
        if (cnt < 3) return 0;
        if (cnt == 3)
            for (i = 0; i < nh; i++)
                for (j = i + 1; j < nh; j++)
                    if (!adj(hs[i], hs[j])) return 0;
    }
    return 1;
}

/* monotone completion bound over the arcs assigned so far */
static int prune(int a)
{
    int rem = NARC - a - 1, b, c, S;
    for (b = 0; b <= a; b++) {
        S = tail[b];
        int cnt = 0;
        for (c = 0; c <= a; c++)
            if ((tail[c] & S) == S && (cv[c] & S)) cnt++;
        if (cnt + rem < 3) return 1;
    }
    return 0;
}

static void dfs(int a)
{
    if (a == NARC) {
        leaves++;
        if (!lattice_ok()) return;
        survivors++;
        if (exact_ok()) {
            feasible++;
            printf("FEASIBLE:");
            for (int b = 0; b < NARC; b++)
                printf(" %s%d[cv=%d,T=%d]", lab[b] >= 0 ? "e" : "g",
                       lab[b] >= 0 ? lab[b] : 0, cv[b], tail[b]);
            printf("\n");
            fflush(stdout);
        }
        return;
    }
    int rest = FULL & ~cv[a], sub = rest;
    for (;;) {
        tail[a] = cv[a] | sub;
        if (!prune(a)) dfs(a + 1);
        if (sub == 0) break;
        sub = (sub - 1) & rest;
    }
}

/* ---- enumerate all set partitions of Z_m (restricted growth strings) --- */
static int rg[16];

static void run_partition(void)
{
    int r = 0, j;
    for (j = 0; j < M; j++) if (rg[j] + 1 > r) r = rg[j] + 1;
    int blocks[16];
    memset(blocks, 0, sizeof blocks);
    for (j = 0; j < M; j++) blocks[rg[j]] |= 1 << j;
    NARC = M + r;
    for (j = 0; j < M; j++) {
        cv[j] = (1 << ((j - 1 + M) % M)) | (1 << j);
        lab[j] = j;
    }
    for (j = 0; j < r; j++) { cv[M + j] = blocks[j]; lab[M + j] = -1; }
    NPART++;
    dfs(0);
}

static void parts(int i, int mx)
{
    if (i == M) { run_partition(); return; }
    for (int v = 0; v <= mx + 1 && v < M; v++) {
        rg[i] = v;
        parts(i + 1, v > mx ? v : mx);
    }
}

int main(int argc, char **argv)
{
    M = argc > 1 ? atoi(argv[1]) : 5;
    FULL = (1 << M) - 1;
    rg[0] = 0;
    parts(1, 0);
    printf("P_%d: %s  (partitions=%d leaves=%lld lattice-survivors=%lld "
           "feasible=%lld)\n", M, feasible ? "FEASIBLE" : "INFEASIBLE",
           NPART, leaves, survivors, feasible);
    return 0;
}
