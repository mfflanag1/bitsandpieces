"""2026-11-14d negative control: the repository's empty-common-core topology [[4,15,8],[4,23,8]]
(14c: every i* violable by float LP).  The certifier must fail there for every i*."""
import json
from common import cases
from farkas import Solver, objective
BL = [[4, 15, 8], [4, 23, 8]]; out = {}
S = {j: Solver(BL, j) for j in range(2)}
for i in range(5):
    n = 0; res = 'ALL_CERTIFIED'
    for j in range(2):
        for vtx, case in cases(BL, i, j):
            st, y = S[j].certify(objective(case, i, j)); n += 1
            if st != 'cert':
                res = dict(status='FAIL', at_case=n, j=j, vertex=vtx, case=[[a, str(b), c] for a, b, c in case],
                           float_box_excess=S[j].violate(objective(case, i, j))[0]); break
        if res != 'ALL_CERTIFIED': break
    out[i] = res; print(i, res if isinstance(res, str) else (res['status'], res['at_case']), flush=True)
json.dump(dict(blocks=BL, players=out), open('control_ecc.json', 'w'), indent=1)
