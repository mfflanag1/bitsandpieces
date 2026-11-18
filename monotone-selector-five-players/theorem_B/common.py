"""2026-11-14d shared definitions (pure Python + Fractions; no floats here).
Games: index 0 = r_0, 1 = r_1, 2+k = q_k.  Coalitions = bitmasks 1..31, N = 31.
Case for (c*_{i*}) with smaller source j (g = G_j <= G_{1-j}): a balanced vertex lam and a
choice a(S) in {0..4} per support coalition; excess(v) = sum lam_S [v^a(S) - (G_a - G_j)[i* in S]] - G_j."""
import json, itertools
from fractions import Fraction as F
import os
REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'inputs')  # copies of the source repository's results/ files
N = 31; P = list(range(1, 31))
BAL = [{S: F(w) for S, w in vtx} for vtx in json.load(open(f'{REPO}/n5_balanced_vertices_exact.json'))['vertices']]
REPS = [o['representative'] for o in json.load(open(f'{REPO}/n5_k23_all_sharp_common_core_classification_exact.json'))['orbits']]
TOPS = [[r[:3], r[3:]] for r in REPS]


def arcs(BL):
    return [(j, 2 + k, BL[j][k]) for j in range(2) for k in range(3)]


def vrel(BL, S):
    """le[a][b] True if v^a(S) <= v^b(S) is implied by (P1),(P2) (transitive closure)."""
    le = [[a == b for b in range(5)] for a in range(5)]
    for s, t, B in arcs(BL):
        le[s][t] = True
        if S & B != B: le[t][s] = True
    for m in range(5):
        for a in range(5):
            for b in range(5):
                if le[a][m] and le[m][b]: le[a][b] = True
    return le


def grel(j):
    """ge[a][b] True if G_a >= G_b is implied ((P1) at N, and G_j <= G_{1-j})."""
    ge = [[a == b for b in range(5)] for a in range(5)]
    for a in range(2, 5):
        ge[a][0] = ge[a][1] = True
    ge[1 - j][j] = True
    return ge


def choices(BL, S, istar, j):
    """Undominated game choices at S.  Term T_a = v^a(S) - (G_a - g)[i* in S].  a is dominated by b
    if v^a(S) <= v^b(S) is implied and (i* not in S or G_a >= G_b implied), so T_a <= T_b on every
    family; ties broken by index."""
    le = vrel(BL, S); ge = grel(j); inS = bool(S >> istar & 1)
    dom = lambda a, b: le[a][b] and (not inS or ge[a][b])
    keep = []
    for a in range(5):
        beaten = False
        for b in range(5):
            if b == a: continue
            if dom(a, b) and (not dom(b, a) or b < a): beaten = True; break
        if not beaten: keep.append(a)
    return keep


def cases(BL, istar, j):
    """Yield (vertex index, tuple of (S, lam_S, a)) for every non-trivial case.  Single-game cases
    are skipped: sum lam_S [v^a(S) - (G_a-g)[i* in S]] - g = sum lam_S v^a(S) - G_a <= 0 by
    balancedness of the exact game v^a (sum_{S ni i*} lam_S = 1)."""
    for vi, lam in enumerate(BAL):
        Ss = sorted(lam)
        opts = [choices(BL, S, istar, j) for S in Ss]
        for ch in itertools.product(*opts):
            if len(set(ch)) == 1: continue
            yield vi, tuple((S, lam[S], a) for S, a in zip(Ss, ch))
