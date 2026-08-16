"""Compare realizable M1 to the GF(2) pure-matroid counterexamples.

The GF(2) family: pick 12 of the 15 nonzero vectors of GF(2)^4 as columns -> a
binary rank-4 matroid on 12 elements.  We enumerate all C(15,12)=455 choices,
dedup by iso-fingerprint, and for each test: 3-base-partitionable? dodge? SBO?
M(K4) minor?  Then contrast with the realizable M1 catalog.

Question: is M(K4)-MINOR-FREENESS the invariant separating dodgeable from
non-dodgeable in this comparison?
"""
import sys, itertools, pickle
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general/rank4')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/breakthrough')
import catalog as C
from matroid import is_sbo
from repr_matroid import matroid_from_matrix, three_partitions, lemma_holds

nonzero = [v for v in itertools.product((0, 1), repeat=4) if any(v)]  # 15 vectors

seen = {}
rows = []
for drop in itertools.combinations(range(15), 3):
    cols = [nonzero[i] for i in range(15) if i not in drop]
    M = matroid_from_matrix(cols, 2, rank=4)
    if M is None:
        continue
    fp = C.fingerprint(M)
    if fp in seen:
        continue
    seen[fp] = 1
    parts = list(three_partitions(M, limit=1))
    partitionable = bool(parts)
    hold = None
    if partitionable:
        hold, _ = lemma_holds(M, {})
    mk4 = C.has_MK4_minor(M)
    sbo = is_sbo(M)
    rows.append(dict(nbases=len(M.bases), partitionable=partitionable,
                     dodge=hold, mk4=mk4, sbo=sbo))

print(f"distinct GF(2) 12-of-15 matroids (by fingerprint): {len(rows)}")
part = [r for r in rows if r['partitionable']]
print(f"  3-base-partitionable: {len(part)}")
cex = [r for r in part if r['dodge'] is False]
print(f"  dodge FAILURES (counterexamples): {len(cex)}")
print(f"  of those, # with M(K4) minor: {sum(1 for r in cex if r['mk4'])}/{len(cex)}")
print(f"  of those, # non-SBO: {sum(1 for r in cex if not r['sbo'])}/{len(cex)}")
ok = [r for r in part if r['dodge'] is True]
print(f"  dodgeable partitionable: {len(ok)}")
print(f"    of those, # with M(K4) minor: {sum(1 for r in ok if r['mk4'])}/{len(ok)}")
print(f"    of those, # M(K4)-minor-FREE: {sum(1 for r in ok if not r['mk4'])}/{len(ok)}")

# separation test within binary family
print("\n--- Separation test (binary 12-of-15 family) ---")
print("partitionable matroids: dodge vs M(K4)-minor cross-tab")
from collections import Counter
ct = Counter()
for r in part:
    ct[(r['mk4'], r['dodge'])] += 1
for (m, d), c in sorted(ct.items()):
    print(f"  mk4_minor={m}  dodge={d} : {c}")

# any M(K4)-minor-FREE binary matroid that FAILS the dodge?
free_fail = [r for r in part if not r['mk4'] and r['dodge'] is False]
print(f"M(K4)-minor-free binary matroids failing dodge: {len(free_fail)}")
pickle.dump(rows, open('/private/tmp/gf2rows.pkl', 'wb'))
