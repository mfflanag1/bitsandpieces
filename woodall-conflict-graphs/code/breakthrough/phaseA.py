"""Phase A: fast invariants on ALL distinct realizable M1 reps.
dodge (critical), connected, M(K4)-minor, binary(no-U24), nbases, circuits.
Global SBO and GF(3/4/5) representability are deferred to phaseB (expensive)."""
import sys, time, pickle
from collections import Counter
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general/rank4')
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/breakthrough')
import catalog as C
from repr_matroid import lemma_holds

reps = pickle.load(open('/private/tmp/reps_collect.pkl', 'rb'))
print(f"loaded {len(reps)} distinct reps")
t0 = time.time()
rows = []
dodge_fail = []
for i, r in enumerate(reps):
    M = r['M']
    nb = len(M.bases)
    uniform = (nb == 495)
    hold, npart = lemma_holds(M, {})
    conn = C.is_connected(M)
    mk4 = C.has_MK4_minor(M)
    binary = C.binary_via_no_U24(M)
    circ = C.circuit_sizes(M)
    rec = dict(idx=i, nbases=nb, uniform=uniform, dodge=hold, npart=npart,
               connected=conn, mk4=mk4, binary=binary, circuits=circ,
               count=r['count'], s3=r['s3'])
    rows.append(rec)
    r['A'] = rec
    if not hold:
        dodge_fail.append(i)
    if i % 25 == 0:
        print(f"  {i}/{len(reps)}  t={time.time()-t0:.1f}s", flush=True)

print(f"\nPhase A done in {time.time()-t0:.1f}s")
print(f"distinct realizable M1: {len(reps)}")
print(f"DODGE FAILURES: {dodge_fail}")
print(f"# dodgeable: {sum(1 for x in rows if x['dodge'])}/{len(rows)}")
print(f"# connected: {sum(1 for x in rows if x['connected'])}")
print(f"# with M(K4) minor: {sum(1 for x in rows if x['mk4'])}")
print(f"# binary (GF2-representable): {sum(1 for x in rows if x['binary'])}")
print(f"# uniform U(4,12): {sum(1 for x in rows if x['uniform'])}")

# cross-tab: connected vs mk4 vs binary vs dodge
print("\nconnected & mk4 :", sum(1 for x in rows if x['connected'] and x['mk4']))
print("connected & binary:", sum(1 for x in rows if x['connected'] and x['binary']))
print("mk4 & dodge=False :", sum(1 for x in rows if x['mk4'] and not x['dodge']))
print("binary present at all:", any(x['binary'] for x in rows))
print("any mk4 minor at all:", any(x['mk4'] for x in rows))

pickle.dump({'reps': reps, 'rows': rows}, open('/private/tmp/phaseA.pkl', 'wb'))
print("saved -> /private/tmp/phaseA.pkl")
