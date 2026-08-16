"""Step 1+2+3 driver: generate tau=3 valid digraphs, build corrected M1, keep
rank-4-on-12, dedup up to iso, compute invariants, mine."""
import sys, os, itertools, random, time, json, pickle
from collections import Counter, defaultdict
_HERE = os.path.dirname(os.path.abspath(__file__))                        # woodall/breakthrough
_GEN = os.path.join(_HERE, os.pardir, 'general')
sys.path.insert(0, _GEN)
sys.path.insert(0, os.path.join(_GEN, 'rank4'))
sys.path.insert(0, _HERE)

from matroid import Matroid
import catalog as C
from m1build_fixed import build_M1
from verify_step0 import compute_tau, is_tau3, is_weakly_connected


def collect(n_per_s3=4000, seed0=0, s3_list=(0, 1, 2, 3), exact_tau_sample=300):
    """Generate, filter tau==3 (fast is_tau3) & rank-4-on-12, dedup by iso.
    Also computes EXACT tau on the first `exact_tau_sample` generated digraphs
    per s3 to report the generator's tau distribution."""
    reps = []          # list of dicts: {'M':M,'key':key,'count':int,'example':arcs}
    key_index = {}     # iso key -> index into reps
    tau_dist = Counter()
    shape_stats = Counter()
    seed = seed0
    for s3 in s3_list:
        exact_done = 0
        for k in range(n_per_s3):
            if k % 200 == 0:
                print(f"  [collect] s3={s3} k={k} distinct={len(reps)} kept={shape_stats['kept']}", flush=True)
            g = C.gen_degree_seq(s3, seed)
            seed += 1
            if g is None:
                shape_stats['gen_fail'] += 1
                continue
            nsrc, arcs = g
            if exact_done < exact_tau_sample:
                tau_dist[(s3, compute_tau(nsrc, arcs))] += 1
                exact_done += 1
            # connectivity filter: a disconnected instance has a nontrivial down-set
            # with an empty dicut (tau=0) and is not a valid tau=3 ACZ instance; the
            # fast is_tau3 now also rejects these, but filter explicitly for diagnostics.
            if not is_weakly_connected(nsrc, arcs):
                shape_stats['disconnected'] += 1
                continue
            if not is_tau3(nsrc, arcs):
                shape_stats['tau_ne_3'] += 1
                continue
            M, active, dV = build_M1(nsrc, arcs)
            if M is None:
                shape_stats['no_bases'] += 1
                continue
            if M.r != 4 or len(M.ground) != 12:
                shape_stats['bad_shape'] += 1
                continue
            shape_stats['kept'] += 1
            # relabel ground to 0..11 for clean iso
            relabel = {e: i for i, e in enumerate(sorted(M.ground))}
            Mr = Matroid(range(12), [frozenset(relabel[x] for x in b) for b in M.bases])
            if len(Mr.bases) == 495:
                key = ('UNIFORM',)      # all U(4,12) are isomorphic
            else:
                key = ('F', C.fingerprint(Mr))   # fast iso-invariant fingerprint
            if key in key_index:
                reps[key_index[key]]['count'] += 1
            else:
                key_index[key] = len(reps)
                reps.append({'M': Mr, 'key': key, 'count': 1,
                             'example': (nsrc, arcs), 's3': s3})
    return reps, tau_dist, shape_stats


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--per', type=int, default=4000)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--out', default=os.path.join(_HERE, 'catalog_data.pkl'))
    args = ap.parse_args()

    t0 = time.time()
    reps, tau_dist, shape = collect(n_per_s3=args.per, seed0=args.seed)
    print(f"[collect] {time.time()-t0:.1f}s  distinct M1 iso-classes: {len(reps)}")
    print(f"[collect] tau distribution emitted by generator: {dict(sorted(tau_dist.items(), key=lambda x:(x[0] is None, x[0])))}")
    print(f"[collect] shape stats: {dict(shape)}")

    # invariants per distinct M1
    print("\n=== CATALOG ===")
    catalog_rows = []
    for i, r in enumerate(reps):
        M = r['M']
        rec = C.invariants(M)
        # uniform representability by MDS bound (avoid futile search)
        if rec['uniform']:
            rec['repr'] = {2: False, 3: False, 4: False, 5: False}
        r['inv'] = rec
        catalog_rows.append((i, r, rec))
        print(f"\n[M1 #{i}] count={r['count']} s3example={r['s3']} nbases={rec['nbases']} "
              f"uniform={rec['uniform']}")
        print(f"    connected={rec['connected']} sbo={rec['sbo']} DODGE={rec['dodge']} "
              f"(npart={rec['npart']}) mk4_minor={rec['mk4_minor']}")
        print(f"    repr GF2/3/4/5 = {[rec['repr'][q] for q in (2,3,4,5)]}  "
              f"binary(noU24)={rec['binary_noU24']}")
        print(f"    circuits={rec['circuits']}")

    # ---- Step 3 mining ----
    print("\n=== MINING ===")
    not_dodge = [i for i, r, rec in catalog_rows if not rec['dodge']]
    conn_nonsbo = [i for i, r, rec in catalog_rows if rec['connected'] and not rec['sbo']]
    print(f"distinct realizable M1: {len(reps)}")
    print(f"connected & non-SBO M1: {conn_nonsbo}")
    print(f"M1 FAILING THE DODGE: {not_dodge}")
    if not_dodge:
        print("  *** MAJOR: a realizable tau=3 M1 fails the dodge! indices:", not_dodge)
    else:
        print("  ALL distinct realizable M1 in this sample are DODGEABLE.")

    # representability summary
    allrep = defaultdict(int)
    for i, r, rec in catalog_rows:
        for q in (2, 3, 4, 5):
            if rec['repr'][q] is True:
                allrep[q] += 1
    print(f"# M1 representable over GF(q): {dict(allrep)} out of {len(reps)}")
    any_field = sum(1 for i,r,rec in catalog_rows if any(rec['repr'][q] is True for q in (2,3,4,5)))
    print(f"# M1 representable over SOME field in {{2,3,4,5}}: {any_field}/{len(reps)}")

    with open(args.out, 'wb') as f:
        pickle.dump({'reps': reps, 'tau_dist': dict(tau_dist), 'shape': dict(shape)}, f)
    print(f"\nsaved -> {args.out}")


if __name__ == "__main__":
    main()
