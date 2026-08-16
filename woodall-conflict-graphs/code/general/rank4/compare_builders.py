"""Certificate: on the valid tau=3 subset, the old (buggy) and corrected M1 builders
produce IDENTICAL matroids.

The old general/rank4/m1build under-constrains M1 (it drops the drop-one-covered-sink
dicut when a source-subset reaches only sinks it fully covers), producing spurious bases.
That triggering condition -- a source-subset S with no arc to an uncovered sink -- is
exactly a nontrivial down-set with an empty dicut, i.e. a tau=0/disconnection witness, so
it can only occur on instances the tau validator discards.  Here we verify empirically
that on every valid tau=3 instance of the informative sweep the two builders agree as
matroids (equal base sets), so the Q8.1 observation is unaffected by the bug.

Run:  python3 compare_builders.py   (writes the tally to stdout; capture to a log)
"""
import sys, os, pickle, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir))            # woodall/general
sys.path.insert(0, HERE)                                     # woodall/general/rank4
sys.path.insert(0, os.path.join(HERE, os.pardir, os.pardir, 'breakthrough'))
import m1build as OLD
import m1build_fixed as FIX


def min_dicut_tau(nsrc, arcs):
    """Exact minimum dicut; val(S)==0 for a nonempty proper S is a tau=0 witness."""
    Nin = {}
    for (u, v) in arcs:
        Nin.setdefault(v, set()).add(u)
    sinks = list(Nin.values())
    if not sinks:
        return 0
    best = min(3, min(len(nb) for nb in sinks))
    found_zero = False
    for r in range(1, nsrc):
        for S in itertools.combinations(range(nsrc), r):
            Sset = set(S)
            val = sum(len(nb & Sset) for nb in sinks if not (nb <= Sset))
            if val == 0:
                found_zero = True
            elif val < best:
                best = val
    return 0 if found_zero else best


def main():
    pkl = os.path.join(HERE, 'nonunif_m1.pkl')
    data = sorted(pickle.load(open(pkl, 'rb')), key=lambda x: x[2])[:900]
    valid = [(n, a, nb) for (n, a, nb) in data if min_dicut_tau(n, a) == 3]
    print('valid tau=3 instances: %d' % len(valid))
    identical = differ = 0
    fixed_nb = []
    for (nsrc, arcs, nb) in valid:
        Mo, _, _ = OLD.build_M1(nsrc, arcs)
        Mf, _, _ = FIX.build_M1(nsrc, arcs)
        bo = frozenset(Mo.bases) if Mo else frozenset()
        bf = frozenset(Mf.bases) if Mf else frozenset()
        if Mf:
            fixed_nb.append(len(Mf.bases))
        if bo == bf:
            identical += 1
        else:
            differ += 1
            print('DIFFER: old=%d fixed=%d fixed_subset_of_old=%s nsrc=%d'
                  % (len(bo), len(bf), bf <= bo, nsrc))
    print('RESULT identical=%d differ=%d (of %d valid)' % (identical, differ, len(valid)))
    if fixed_nb:
        nonunif = [b for b in fixed_nb if b < 495]
        print('corrected-builder #bases over valid: min=%d max=%d; non-uniform min=%d'
              % (min(fixed_nb), max(fixed_nb), min(nonunif) if nonunif else -1))
    print('CONCLUSION: old and fixed builders agree as matroids on all valid tau=3'
          if differ == 0 else 'CONCLUSION: builders DISAGREE on some valid instance')


if __name__ == '__main__':
    main()
