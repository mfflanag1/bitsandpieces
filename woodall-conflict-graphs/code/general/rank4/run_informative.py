"""Q8.1 (rho=4, tau=3) sweep over the most-degenerate harvested M1, WITH tau validation.

The harvested candidates in nonunif_m1.pkl are emitted by the structured generator,
which does NOT guarantee tau(D)=3: some emitted digraphs have a smaller minimum dicut
(tau<=2) or are disconnected (tau=0).  Those are not valid ACZ (3,4)-bipartite rho=4
instances and must be discarded before drawing any Q8.1 conclusion.  This driver first
computes the EXACT minimum dicut of every candidate (min_dicut_tau), keeps only the
valid tau=3 subset, and reports the SBO / dodge outcome on that subset alone.

M1 is built with the CORRECTED builder (breakthrough/m1build_fixed): the old
general/rank4/m1build under-constrains M1 (it drops the drop-one-covered-sink dicut
when a source-subset covers every sink it reaches, req = cov(S)-|S|), reporting
SPURIOUS bases that bias the matroid toward looking freer / more SBO.  The pkl still
stores the OLD builder's #bases (used only to pick the degenerate slice); every SBO /
base-count verdict here is recomputed from m1build_fixed.
"""
import sys, pickle, time, itertools
import os
_HERE = os.path.dirname(os.path.abspath(__file__))                  # woodall/general/rank4
sys.path.insert(0, os.path.join(_HERE, os.pardir))                  # woodall/general
sys.path.insert(0, _HERE)                                           # woodall/general/rank4
sys.path.insert(0, os.path.join(_HERE, os.pardir, os.pardir, 'breakthrough'))
from matroid import is_sbo
from m1build_fixed import build_M1
from repr_matroid import three_partitions
from collections import Counter


def min_dicut_tau(nsrc, arcs):
    """Exact minimum dicut of a source->sink bipartite digraph.

    Every down-set is U = S u {sinks fully covered by S} for some source subset S;
    for fixed S the minimum leaving-cut takes T = all covered sinks, giving
        val(S) = sum over sinks t with Nin(t) NOT subset of S of |Nin(t) & S|.
    Ranging over nonempty PROPER S gives every nontrivial down-set's minimal cut.
    val(S)==0 is a nontrivial down-set with empty dicut => disconnected => tau=0.
    A size-3 dicut always exists (V minus one indeg-3 sink), so tau<=3.
    """
    Nin = {}
    for (u, v) in arcs:
        Nin.setdefault(v, set()).add(u)
    sinks = list(Nin.values())
    if not sinks:
        return 0
    best = min(3, min(len(nb) for nb in sinks))
    found_zero = False
    for r in range(1, nsrc):                     # nonempty proper source subsets
        for S in itertools.combinations(range(nsrc), r):
            Sset = set(S)
            val = 0
            for nb in sinks:
                if not (nb <= Sset):
                    val += len(nb & Sset)
            if val == 0:
                found_zero = True
            elif val < best:
                best = val
    return 0 if found_zero else best


def main():
    data = pickle.load(open(os.path.join(_HERE, 'nonunif_m1.pkl'), 'rb'))
    data = sorted(data, key=lambda x: x[2])       # ascending #bases (most degenerate first)
    slice900 = data[:900]

    # ---- tau validation: keep only genuine tau=3 instances ----
    tau_split = Counter()
    valid = []
    for (nsrc, arcs, nb) in slice900:
        tau = min_dicut_tau(nsrc, arcs)
        if tau == 3:
            tau_split['tau3_valid'] += 1
            valid.append((nsrc, arcs, nb))
        elif tau == 0:
            tau_split['tau0_disconnected'] += 1
        else:
            tau_split[f'tau{tau}'] += 1
    print('[validate] tau split over the 900 most-degenerate candidates:',
          dict(tau_split), flush=True)
    print('[validate] OLD-builder #bases (pkl, slicing only): ALL 900 min=%d max=%d' %
          (slice900[0][2], slice900[-1][2]), flush=True)

    # ---- Q8.1 sweep on the valid subset only, CORRECTED builder ----
    stats = Counter(); t0 = time.time(); fails = []
    fixed_nb = []                                  # corrected-builder #bases over valid tau=3
    for idx, (nsrc, arcs, nb) in enumerate(valid):
        if idx % 100 == 0:
            print('[%d/%d] oldnb=%d %s (%ds)' %
                  (idx, len(valid), nb, dict(stats), time.time() - t0), flush=True)
        M, a, dV = build_M1(nsrc, arcs)
        if M is None or M.r != 4 or len(M.ground) != 12:
            stats['bad_shape'] += 1; continue
        nbf = len(M.bases)
        fixed_nb.append(nbf)
        if nbf == 495:
            stats['uniform'] += 1; continue        # U(4,12), SBO
        stats['nonuniform'] += 1
        if is_sbo(M):
            stats['global_sbo'] += 1; continue
        stats['not_globally_sbo'] += 1
        ok = False
        for parts in three_partitions(M):
            if any(is_sbo(M.restrict(frozenset(parts[i] | parts[j])))
                   for i, j in ((0, 1), (0, 2), (1, 2))):
                ok = True; break
        if ok:
            stats['dodge_ok'] += 1
        else:
            stats['dodge_FAIL'] += 1; fails.append((nsrc, arcs, nb))
            print('*** DODGE FAIL oldnb=%d nsrc=%d arcs=%s' % (nb, nsrc, arcs), flush=True)
    print('FINAL', dict(stats), '(%ds)' % (time.time() - t0))
    if fixed_nb:
        nonunif = [b for b in fixed_nb if b < 495]
        print('CORRECTED-builder #bases over %d valid tau=3: min=%d max=%d; '
              'non-uniform count=%d, non-uniform min=%s' %
              (len(fixed_nb), min(fixed_nb), max(fixed_nb), len(nonunif),
               min(nonunif) if nonunif else 'n/a'), flush=True)
    if fails:
        pickle.dump(fails, open(os.path.join(_HERE, 'lemma_fails.pkl'), 'wb')); print('SAVED fails')
    else:
        print('NO failures: all %d VALID tau=3 M1 satisfy Q8.1 (global SBO or dodge).'
              % len(valid))


if __name__ == "__main__":
    main()
