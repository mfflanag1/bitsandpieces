"""SOUND, EXHAUSTIVE decider for the finite condition P_m (Definition def:Pm).

No SAT, no CEGAR, no clause learning: a direct enumeration of the entire finite
placement space, with only PROVEN-necessary pruning.  This is the decider whose
absence forced the withdrawal of the C_5 forall-N claim.

------------------------------------------------------------------------------
THE OBJECT
------------------------------------------------------------------------------
A P_m configuration is (paper Def. def:Pm, Lemma lem:count, Lemma lem:sep):

  * m HOLE ARCS e_0..e_{m-1}, cv(e_i) = {i-1, i} (mod m)     [Arc-Separation]
  * r <= m G-ARCS whose cross-vectors (blocks) PARTITION Z_m [Counting Fact]
  * for every arc a, a TAIL PROFILE T_a subseteq Z_m with cv_a subseteq T_a;
    head_a = T_a \ cv_a.
  * H_m := the multi-digraph on R = {all T_a and head_a} with those m+r arcs.

Feasible iff (A) tau(H_m) >= 3 and (B) no down-set of H_m has cut exactly 3
carrying two non-adjacent hole arcs.

The search space is FINITE and N-independent, so an exhaustive scan of it is a
sound and complete decision of P_m.  P_m infeasible => no induced C_m in the
size-3 conflict graph of any tau=3 digraph, on any number of vertices
(Lemma lem:oddreduction).

------------------------------------------------------------------------------
PRUNING (each prune is a proven necessary condition, so INFEASIBLE stays sound)
------------------------------------------------------------------------------
For S subseteq Z_m nonempty let B_S = {P in R : S subseteq P}.  B_S is a down-set
of H_m (heads never gain coordinates), and

        delta^+(B_S) = { a : S subseteq T_a  and  cv_a cap S != empty }.

B_S is nontrivial iff some tail contains S (nonempty: that tail is in R; proper:
head(e_j) omits j for any j in S).  Hence tau(H_m) >= 3 forces

  (P1)  for every nonempty S contained in at least one tail,
        #{a : S subseteq T_a, cv_a cap S != empty} >= 3.

Specialising S = T_a gives the cheap monotone prune

  (P2)  for every arc a, #{b : T_b superseteq T_a, cv_b cap T_a != empty} >= 3,

in particular every subseteq-MAXIMAL tail is the tail of >= 3 arcs.

These are necessary, never sufficient; every survivor is then subjected to the
FULL check (all down-sets of H_m enumerated, tau and chords computed exactly).
"""

import sys
import time
from itertools import combinations


# ---------------------------------------------------------------------------
# set partitions of Z_m (the g-arc blocks), as lists of bitmasks
# ---------------------------------------------------------------------------

def set_partitions(n):
    """All partitions of {0..n-1} as lists of bitmasks (restricted growth)."""
    a = [0] * n
    b = [0] * n           # b[i] = max(a[0..i-1])

    def rec(i):
        if i == n:
            r = max(a[:n]) + 1 if n else 0
            blocks = [0] * r
            for j in range(n):
                blocks[a[j]] |= 1 << j
            yield blocks
            return
        hi = b[i - 1] + 1 if i else 0
        for v in range(hi + 1):
            a[i] = v
            if i + 1 < n:
                b[i] = max(b[i - 1], v) if i else v
            yield from rec(i + 1)

    yield from rec(0)


def popcount(x):
    return bin(x).count('1')


# ---------------------------------------------------------------------------
# full exact check of one configuration
# ---------------------------------------------------------------------------

class Config:
    """arcs: list of (tail_mask, head_mask, hole_label or None)."""

    def __init__(self, m, arcs):
        self.m = m
        self.arcs = arcs

    def profiles(self):
        R = set()
        for (t, h, _) in self.arcs:
            R.add(t)
            R.add(h)
        return sorted(R)

    def weakly_connected(self):
        R = self.profiles()
        idx = {p: i for i, p in enumerate(R)}
        parent = list(range(len(R)))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for (t, h, _) in self.arcs:
            a, b = find(idx[t]), find(idx[h])
            if a != b:
                parent[a] = b
        return len({find(i) for i in range(len(R))}) == 1

    def adjacent(self, i, k):
        d = (i - k) % self.m
        return d == 1 or d == self.m - 1

    def full_check(self, want_witness=False):
        """Exact (A) and (B) over EVERY down-set of H_m.

        Returns (feasible, info).  info['tau'] and info['chord'] describe the
        first failure when infeasible."""
        R = self.profiles()
        V = len(R)
        idx = {p: i for i, p in enumerate(R)}
        A = [(idx[t], idx[h], lab) for (t, h, lab) in self.arcs]
        if not self.weakly_connected():
            return False, {'reason': 'disconnected', 'tau': 0}
        # V <= (m+r)+1 is guaranteed once connected, so 2^V is small
        best_tau = None
        chord = None
        for mask in range(1, (1 << V) - 1):
            ok = True
            for (ti, hi, _) in A:
                if (mask >> hi) & 1 and not (mask >> ti) & 1:
                    ok = False
                    break
            if not ok:
                continue                      # not a down-set
            leaving = [lab for (ti, hi, lab) in A
                       if ((mask >> ti) & 1) and not ((mask >> hi) & 1)]
            c = len(leaving)
            if best_tau is None or c < best_tau:
                best_tau = c
                if c < 3:
                    return False, {'reason': 'tau', 'tau': c, 'mask': mask}
            if c == 3:
                hs = [lab for lab in leaving if lab is not None]
                for i, k in combinations(hs, 2):
                    if not self.adjacent(i, k):
                        chord = (mask, i, k)
                        return False, {'reason': 'chord', 'chord': chord,
                                       'tau': best_tau}
        if best_tau is None:
            return False, {'reason': 'no nontrivial down-set', 'tau': None}
        return True, {'tau': best_tau, 'V': V, 'arcs': len(A)}


# ---------------------------------------------------------------------------
# the exhaustive search
# ---------------------------------------------------------------------------

class PmSearch:
    def __init__(self, m, verbose=False, collect=0):
        self.m = m
        self.full = (1 << m) - 1
        self.verbose = verbose
        self.collect = collect          # how many feasible configs to keep
        self.feasible = []
        self.n_leaves = 0
        self.n_survivors = 0
        self.n_full_checked = 0

    # -- P1 / P2 test on a COMPLETE assignment ------------------------------
    def lattice_ok(self, cvs, tails):
        """(P1) for every nonempty S contained in some tail:
        #{a : S subseteq T_a and cv_a cap S != 0} >= 3, and if == 3 no chord."""
        m, full = self.m, self.full
        n = len(cvs)
        # candidate S: every nonempty subset of every tail.  Iterate over all
        # nonempty S <= full and test containment (2^m * n, m small).
        for S in range(1, full + 1):
            contained = False
            cnt = 0
            holes = []
            for a in range(n):
                if tails[a] & S == S:
                    contained = True
                    if cvs[a] & S:
                        cnt += 1
                        if self.labels[a] is not None:
                            holes.append(self.labels[a])
            if not contained:
                continue
            if cnt < 3:
                return False
            if cnt == 3 and len(holes) >= 2:
                for i, k in combinations(holes, 2):
                    d = (i - k) % m
                    if d != 1 and d != m - 1:
                        return False
        return True

    def run(self, report_every=0):
        m, full = self.m, self.full
        windows = [((1 << ((i - 1) % m)) | (1 << i)) for i in range(m)]
        t0 = time.time()
        for blocks in set_partitions(m):
            r = len(blocks)
            cvs = windows + blocks
            self.labels = list(range(m)) + [None] * r
            n = len(cvs)
            # per-arc list of admissible tails: supersets of cv_a
            choices = []
            for a in range(n):
                cv = cvs[a]
                rest = full & ~cv
                sub = rest
                opts = []
                while True:
                    opts.append(cv | sub)
                    if sub == 0:
                        break
                    sub = (sub - 1) & rest
                choices.append(opts)
            tails = [0] * n
            self._dfs(0, n, cvs, choices, tails)
            if report_every and self.verbose:
                print(f"  partition r={r} blocks={[bin(b) for b in blocks]} "
                      f"leaves={self.n_leaves} surv={self.n_survivors} "
                      f"feas={len(self.feasible)} t={time.time()-t0:.1f}s",
                      flush=True)
        return self.feasible

    def _dfs(self, a, n, cvs, choices, tails):
        if a == n:
            self.n_leaves += 1
            if not self.lattice_ok(cvs, tails):
                return
            self.n_survivors += 1
            arcs = [(tails[b], tails[b] & ~cvs[b], self.labels[b])
                    for b in range(n)]
            cfg = Config(self.m, arcs)
            self.n_full_checked += 1
            ok, info = cfg.full_check()
            if ok:
                if len(self.feasible) < max(self.collect, 1):
                    self.feasible.append((arcs, info))
                elif self.collect == 0:
                    self.feasible.append((arcs, info))
            return
        for t in choices[a]:
            tails[a] = t
            if self._prune(a, cvs, tails, n):
                continue
            self._dfs(a + 1, n, cvs, choices, tails)
        tails[a] = 0

    def _prune(self, a, cvs, tails, n):
        """(P2) monotone completion bound on the arcs assigned so far.

        For each assigned arc b, S = T_b is contained in a tail, so it will need
        #{c : T_c superseteq T_b, cv_c cap T_b != 0} >= 3 at the leaf.  Arcs not
        yet assigned can add at most (n - a - 1) to that count."""
        rem = n - a - 1
        for b in range(a + 1):
            S = tails[b]
            cnt = 0
            for c in range(a + 1):
                if tails[c] & S == S and (cvs[c] & S):
                    cnt += 1
            if cnt + rem < 3:
                return True
        return False


# ---------------------------------------------------------------------------

def decide(m, verbose=True, collect=3):
    t0 = time.time()
    s = PmSearch(m, verbose=verbose, collect=collect)
    feas = s.run(report_every=1)
    dt = time.time() - t0
    verdict = 'FEASIBLE' if feas else 'INFEASIBLE'
    print(f"P_{m}: {verdict}  (leaves={s.n_leaves}, lattice-survivors="
          f"{s.n_survivors}, full-checked={s.n_full_checked}, "
          f"feasible-found={len(feas)}, {dt:.1f}s)", flush=True)
    for arcs, info in feas[:collect]:
        print(f"   witness tau={info['tau']} V={info['V']}: ", end='')
        print(' '.join(f"{'e' if lab is not None else 'g'}"
                       f"{lab if lab is not None else ''}:"
                       f"{t:0{m}b}->{h:0{m}b}" for (t, h, lab) in arcs))
    return verdict, s


if __name__ == '__main__':
    for m in [int(x) for x in sys.argv[1:]]:
        decide(m)
