"""Driver: float model of the recursion on .01 seed grids; records best S per s."""
import sys, json
import numpy as np
import recursion_float as R

M = int(sys.argv[1]) if len(sys.argv) > 1 else 100
s_seeds = [round(k/100, 2) for k in range(220, 300)]
S_grid = [round(k/100, 2) for k in range(301, 400)]
out = {}
for grouped in (False, True):
    Hs, hs, table = R.run(M=M, grouped=grouped, passes=80, s_seeds=s_seeds, S_grid=S_grid)
    # best S for each s at the fixed point
    best = {}
    for (s, S), ps in table.items():
        v0, v1 = S*(1 - 1/s), S - 1
        fb = 0.0
        for j in range(int(np.floor(v0*M)), int(np.ceil(v1*M))):
            l, r = max(v0, j/M), min(v1, (j + 1)/M)
            if r > l:
                fb += 0.5*(np.log(r/l) + np.log((S - l)/(S - r)))*hs[j + 1]
        val = ps + Hs[int(round(S*M))] + fb
        if s not in best or val > best[s][1]:
            best[s] = (S, val, ps)
    tag = 'grouped' if grouped else 'ungrouped'
    print(tag, 'M', M, 'H(2)=%.12f H(2.4)=%.12f H(3)=%.12f h(3)=%.12f' % (Hs[2*M], Hs[int(2.4*M)], Hs[3*M], hs[3*M]))
    print('  best seeds (s, S, value, psi):', [(s, best[s][0], round(best[s][1], 6), round(best[s][2], 6)) for s in s_seeds[::5]])
    out[tag] = {'H2': Hs[2*M], 'H3': Hs[3*M], 'h3': hs[3*M], 'best': {str(s): best[s] for s in best}}
json.dump(out, open(f'recursion_float_M{M}.json', 'w'), indent=1)
