"""2026-11-14d. For one sharp orbit and each shift player i*: try to certify every non-trivial
(c*_{i*}) case (both smaller-source choices j) by an exactly verified Farkas certificate.
Stops an i* at its first case with no certificate (float infeasible / rounding failure) and records
that case plus a float violating family.  Writes certs/orbit{o}_i{i}.json.gz and summary/orbit{o}.json.
Usage: run_orbit.py orbit_index"""
import sys, json, gzip, time, os
from common import TOPS, cases
from farkas import Solver, objective
o = int(sys.argv[1]); BL = TOPS[o]
os.makedirs('certs', exist_ok=True); os.makedirs('summary', exist_ok=True)
summ = dict(orbit=o, blocks=BL, players={})
S = {j: Solver(BL, j) for j in range(2)}
for i in range(5):
    t0 = time.time(); recs = []; n = 0; fail = None
    for j in range(2):
        for vtx, case in cases(BL, i, j):
            c = objective(case, i, j); st, y = S[j].certify(c); n += 1
            if st != 'cert':
                val, z = S[j].violate(c)
                fail = dict(j=j, vertex=vtx, case=[[Sm, str(l), a] for Sm, l, a in case], info=str(y),
                            float_max_excess_in_box=val, games=[list(map(float, z[a * 31:(a + 1) * 31])) for a in range(5)])
                break
            recs.append(dict(j=j, vertex=vtx, case=[[Sm, str(l), a] for Sm, l, a in case],
                             y=[[list(S[j].R[r][0]), str(v)] for r, v in sorted(y.items())]))
        if fail: break
    ent = dict(cases_certified=n - (1 if fail else 0), seconds=round(time.time() - t0, 1))
    if fail: ent['status'] = 'FAIL'; ent['first_failure'] = fail
    else:
        ent['status'] = 'ALL_CERTIFIED'
        with gzip.open(f'certs/orbit{o:02d}_i{i}.json.gz', 'wt') as f:
            json.dump(dict(orbit=o, blocks=BL, istar=i, certificates=recs), f)
    summ['players'][i] = ent
    print(o, i, ent['status'], ent['cases_certified'], ent['seconds'], flush=True)
json.dump(summ, open(f'summary/orbit{o:02d}.json', 'w'), indent=1)
