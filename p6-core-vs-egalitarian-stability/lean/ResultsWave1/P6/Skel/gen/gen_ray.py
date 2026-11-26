#!/usr/bin/env python3
"""Generate the Proposition 3 certificate data for ResultsWave1/P6/Skel.

The checker in `Skel/Defs.lean` (functions `nonnegOn`, `posOn`, `eqOn`, `achi`,
`mwValid`, `inOK`, `clsOK`, `roundOK`, `pieceOK`) is mirrored here exactly, in exact
rational arithmetic, so that every generated piece passes `decide +kernel`.

Players are 0..5 (paper player i is index i-1); coalitions are bitmasks 1..63
(`maskOf S = sum_{i in S} 2^i`, as in Lean).

    python3 gen_ray.py            # writes ../RayData*.lean and ../RayCert*.lean
    python3 gen_ray.py --dry-run  # only prints the pieces

The game: v_t(S) = w(S) + t*|S ∩ {0,4}|, w = min(U, V), U = (0,1,0,1,2,0),
V = (1,0,1,0,0,2).
"""
import sys, os
from fractions import Fraction as F

N = 6
FULL = 63
U = [0, 1, 0, 1, 2, 0]
V = [1, 0, 1, 0, 0, 2]
C = [1, 0, 0, 0, 1, 0]
MASKS = range(1, 64)


def mem(m, i):
    return (m >> i) & 1 == 1


def members(m):
    return [i for i in range(N) if mem(m, i)]


def card(m):
    return bin(m).count("1")


def wq(m):
    return F(min(sum(U[i] for i in members(m)), sum(V[i] for i in members(m))))


def vAff(m):
    return (wq(m), F(sum(C[i] for i in members(m))))


def add(f, g):
    return (f[0] + g[0], f[1] + g[1])


def sub(f, g):
    return (f[0] - g[0], f[1] - g[1])


def at(f, q):
    return f[0] + f[1] * q


ZERO = (F(0), F(0))

# ---- intervals ------------------------------------------------------------
# ('pt', q) | ('opn', lo, hi) | ('ray', lo)


def nonnegOn(I, f):
    if I[0] == 'pt':
        return at(f, I[1]) >= 0
    if I[0] == 'opn':
        return at(f, I[1]) >= 0 and at(f, I[2]) >= 0
    return at(f, I[1]) >= 0 and f[1] >= 0


def posOn(I, f):
    if I[0] == 'pt':
        return at(f, I[1]) > 0
    if I[0] == 'opn':
        return nonnegOn(I, f) and (at(f, I[1]) > 0 or at(f, I[2]) > 0)
    return nonnegOn(I, f) and (at(f, I[1]) > 0 or f[1] > 0)


def eqOn(I, f, g):
    if I[0] == 'pt':
        return at(f, I[1]) == at(g, I[1])
    return f == g


def sample(I):
    if I[0] == 'pt':
        return I[1]
    if I[0] == 'opn':
        return (I[1] + I[2]) / 2
    return I[1] + 1

# ---- symbolic procedure ---------------------------------------------------
# state = (P mask, gamma list of Aff)


def achi(st, S, i):
    P, g = st
    if mem(P, i):
        return g[i]
    num = vAff(S)
    for j in members(S & P):
        num = sub(num, g[j])
    c = card(S & ~P & FULL)
    if c == 0:
        return ZERO
    return (num[0] / c, num[1] / c)


def sumChi(st, S):
    s = ZERO
    for i in members(S):
        s = add(s, achi(st, S, i))
    return s


def mwValid(I, st, m, i):
    if m == 0 or not mem(m, i):
        return False
    f = achi(st, m, i)
    return all(nonnegOn(I, sub(f, achi(st, T, i))) for T in MASKS if mem(T, i))


def inOK(I, st, mw, S):
    if not eqOn(I, sumChi(st, S), vAff(S)):
        return False
    return all(mwValid(I, st, mw[i], i) and eqOn(I, achi(st, S, i), achi(st, mw[i], i))
               for i in members(S))


def clsOK(I, st, mw, S, c):
    if c == 'in':
        return inOK(I, st, mw, S)
    if c == 'sum':
        s = sub(sumChi(st, S), vAff(S))
        return posOn(I, s) or posOn(I, sub(ZERO, s))
    _, i, T = c
    return mem(S, i) and mem(T, i) and posOn(I, sub(achi(st, T, i), achi(st, S, i)))


class Fail(Exception):
    pass


def one_round(I, st):
    """Return (mw, cls, next_state) or raise Fail."""
    ts = sample(I)
    P, g = st
    chiv = {(S, i): at(achi(st, S, i), ts) for S in MASKS for i in members(S)}
    mx = [max(chiv[(T, i)] for T in MASKS if mem(T, i)) for i in range(N)]
    mw = []
    for i in range(N):
        cand = [T for T in MASKS if mem(T, i) and chiv[(T, i)] == mx[i]]
        good = [T for T in cand if mwValid(I, st, T, i)]
        mw.append(good[0] if good else 0)
    cls = {}
    for S in MASKS:
        is_adm = (at(sumChi(st, S), ts) == at(vAff(S), ts)
                  and all(chiv[(S, i)] == mx[i] for i in members(S)))
        if is_adm:
            if not inOK(I, st, mw, S):
                raise Fail(('in', S))
            cls[S] = 'in'
            continue
        if clsOK(I, st, mw, S, 'sum'):
            cls[S] = 'sum'
            continue
        found = None
        for i in members(S):
            if mw[i] and clsOK(I, st, mw, S, ('dom', i, mw[i])):
                found = ('dom', i, mw[i]); break
        if found is None:
            for i in members(S):
                for T in MASKS:
                    if mem(T, i) and clsOK(I, st, mw, S, ('dom', i, T)):
                        found = ('dom', i, T); break
                if found:
                    break
        if found is None:
            raise Fail(('out', S))
        cls[S] = found
    P2 = 0
    for S in MASKS:
        if cls[S] == 'in':
            P2 |= S
    g2 = list(g)
    for i in range(N):
        if mem(P2, i) and not mem(P, i):
            assert mwValid(I, st, mw[i], i)
            g2[i] = achi(st, mw[i], i)
    return mw, cls, (P2, g2)


def cert_piece(I):
    st = (0, [ZERO] * N)
    rounds = []
    while True:
        mw, cls, st2 = one_round(I, st)
        if st2[0] == st[0]:
            raise Fail(('stuck', st[0]))
        rounds.append((mw, cls, st2))
        st = st2
        if st[0] == FULL:
            return rounds


def crossings(I, st_list):
    """All interior roots of differences of chi values that matter, for splitting."""
    lo, hi = I[1], (I[2] if I[0] == 'opn' else None)
    pts = set()
    for st in st_list:
        for i in range(N):
            if mem(st[0], i):
                continue
            fs = {achi(st, T, i) for T in MASKS if mem(T, i)}
            fs = list(fs)
            for a in range(len(fs)):
                for b in range(a + 1, len(fs)):
                    d = sub(fs[a], fs[b])
                    if d[1] != 0:
                        r = -d[0] / d[1]
                        if r > lo and (hi is None or r < hi):
                            pts.add(r)
        for S in MASKS:
            d = sub(sumChi(st, S), vAff(S))
            if d[1] != 0:
                r = -d[0] / d[1]
                if r > lo and (hi is None or r < hi):
                    pts.add(r)
    return sorted(pts)


def states_at(q):
    """Symbolic-at-a-point run, used only to collect states for crossings."""
    rounds = cert_piece(('pt', q))
    return [(0, [ZERO] * N)] + [r[2] for r in rounds]


def solve_open(lo, hi):
    """Certify the open interval (lo, hi) (hi None = ray), splitting as needed.
    Returns a list of breakpoints strictly inside, and the pieces."""
    I = ('opn', lo, hi) if hi is not None else ('ray', lo)
    try:
        return [], [(I, cert_piece(I))]
    except Fail:
        pass
    ts = sample(I)
    pts = crossings(I, states_at(ts))
    if not pts:
        raise RuntimeError(f"cannot certify {I} and no crossings")
    # split at the crossing nearest the sample point
    b = min(pts, key=lambda r: abs(r - ts))
    bl, pl = solve_open(lo, b)
    br, pr = solve_open(b, hi)
    return bl + [b] + br, pl + [(('pt', b), cert_piece(('pt', b)))] + pr


def solve():
    main_bps = [F(0), F(2, 3), F(1)]
    bps, pieces = [], []
    for j, lo in enumerate(main_bps):
        hi = main_bps[j + 1] if j + 1 < len(main_bps) else None
        bps.append(lo)
        pieces.append((('pt', lo), cert_piece(('pt', lo))))
        b, p = solve_open(lo, hi)
        bps += b
        pieces += p
    return bps, pieces

# ---- formula of Proposition 3 ------------------------------------------------


def F1(): return [(F(1, 2), F(3, 4)), (F(1, 2), F(1, 4)), (F(1, 2), F(3, 4)), (F(1, 2), F(1, 4)), (F(1), F(1, 2)), (F(1), F(1, 2))]
def F2(): return [(F(0), F(3, 2)), (F(1), F(-1, 2)), (F(1), F(0)), (F(1), F(-1, 2)), (F(1), F(1, 2)), (F(1), F(1, 2))]
def F3(): return [(F(1, 2), F(1)), (F(1, 2), F(0)), (F(1), F(0)), (F(1, 2), F(0)), (F(1, 2), F(1)), (F(3, 2), F(0))]


def lowerEnd(I): return I[1]


def meetsLe(I, c):
    return I[1] <= c if I[0] == 'pt' else I[1] < c


def meetsGe(I, c):
    if I[0] == 'pt': return c <= I[1]
    if I[0] == 'opn': return c < I[2]
    return True


def meetsLt(I, c):
    return I[1] < c


def meetsGt(I, c):
    if I[0] == 'pt': return c < I[1]
    if I[0] == 'opn': return c < I[2]
    return True


def check_spec(I, rounds):
    g = rounds[-1][2][1]
    ok = True
    if meetsLe(I, F(2, 3)):
        ok &= all(eqOn(I, g[i], F1()[i]) for i in range(N))
    if meetsGe(I, F(2, 3)) and meetsLe(I, F(1)):
        ok &= all(eqOn(I, g[i], F2()[i]) for i in range(N))
    if meetsGe(I, F(1)):
        ok &= all(eqOn(I, g[i], F3()[i]) for i in range(N))
    Ps = [r[2][0] for r in rounds]
    k = len(rounds)
    if meetsGt(I, F(0)) and meetsLt(I, F(2, 3)):
        ok &= k == 3 and Ps[0] == 0b110000 and Ps[1] == 0b110101
    if meetsGt(I, F(2, 3)) and meetsLt(I, F(1)):
        ok &= k == 3 and Ps[0] == 0b110000 and Ps[1] == 0b110001
    if meetsGt(I, F(1)):
        ok &= k == 3 and Ps[0] == 0b010001 and Ps[1] == 0b110101
    return ok

# ---- Lean output -------------------------------------------------------------


def lq(x):
    x = F(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)" if x.numerator >= 0 else f"(({x.numerator}) : ℚ)"
    return f"(({x.numerator}) / {x.denominator} : ℚ)"


def litv(I):
    if I[0] == 'pt': return f".pt {lq(I[1])}"
    if I[0] == 'opn': return f".opn {lq(I[1])} {lq(I[2])}"
    return f".ray {lq(I[1])}"


def lcls(c):
    if c == 'in': return ".isIn"
    if c == 'sum': return ".outSum"
    return f"(.outDom {c[1]} {c[2]})"


def lstate(st):
    P, g = st
    gs = ", ".join(f"({lq(a)}, {lq(b)})" for (a, b) in g)
    return f"⟨ofMask {P}, ![{gs}]⟩"


def lpiece(I, rounds):
    certs = []
    for mw, cls, _ in rounds:
        clsl = [".isIn"] + [lcls(cls[S]) for S in MASKS]
        certs.append("      ⟨[" + ", ".join(map(str, mw)) + "],\n        [" +
                     ", ".join(clsl) + "]⟩")
    sts = ",\n      ".join(lstate(r[2]) for r in rounds)
    return (f"  {{ I := {litv(I)},\n    certs := [\n" + ",\n".join(certs) +
            f"],\n    sts := [\n      {sts}] }}")


HEADER = """import ResultsWave1.P6.Skel.Defs

/-! GENERATED by `Skel/gen/gen_ray.py` -- do not edit.
Proposition 3 certificate data, chunk {j}: pieces {a}..{b} of the cover of `t ≥ 0`. -/

namespace P6.Skel

"""


def main():
    dry = "--dry-run" in sys.argv
    bps, pieces = solve()
    for I, rounds in pieces:
        assert check_spec(I, rounds), I
    print(f"{len(pieces)} pieces; breakpoints: {[str(b) for b in bps]}")
    for I, rounds in pieces:
        print(" ", I[0], *[str(x) for x in I[1:]], "rounds", len(rounds),
              "groups", [bin(r[2][0]) for r in rounds])
    if dry:
        return
    here = os.path.dirname(os.path.abspath(__file__))
    out = os.path.dirname(here)
    CH = int(os.environ.get("CHUNK", "4"))
    chunks = [pieces[i:i + CH] for i in range(0, len(pieces), CH)]
    names = []
    for j, ch in enumerate(chunks):
        name = f"RayData{j:02d}"
        names.append(name)
        a = j * CH
        body = HEADER.format(j=j, a=a, b=a + len(ch) - 1)
        body += f"def pieces{j:02d} : List Piece := [\n" + ",\n".join(lpiece(I, r) for I, r in ch) + "]\n\nend P6.Skel\n"
        open(os.path.join(out, name + ".lean"), "w").write(body)
        cert = (f"import ResultsWave1.P6.Skel.{name}\n\n"
                f"/-! GENERATED by `Skel/gen/gen_ray.py`: kernel check of chunk {j}. -/\n\n"
                f"namespace P6.Skel\n\nset_option maxRecDepth 200000 in\n"
                f"theorem pieces{j:02d}_ok : pieces{j:02d}.all pieceOK = true := by decide +kernel\n\n"
                f"end P6.Skel\n")
        open(os.path.join(out, f"RayCert{j:02d}.lean"), "w").write(cert)
    imports = "\n".join(f"import ResultsWave1.P6.Skel.RayCert{j:02d}" for j in range(len(chunks)))
    allp = " ++ ".join(f"pieces{j:02d}" for j in range(len(chunks)))
    proof_lines = []
    allok = ("theorem allPieces_ok : allPieces.all pieceOK = true := by\n"
             "  simp only [allPieces, List.all_append, " +
             ", ".join(f"pieces{j:02d}_ok" for j in range(len(chunks))) + ", Bool.and_self]\n")
    bpl = "[" + ", ".join(lq(b) for b in bps[1:]) + "]"
    agg = (f"{imports}\n\n/-! GENERATED by `Skel/gen/gen_ray.py`: all pieces, their kernel check,\n"
           f"and the cover of `t ≥ 0` by the piece intervals. -/\n\nnamespace P6.Skel\n\n"
           f"/-- The {len(pieces)} pieces (points and open intervals) covering `t ≥ 0`. -/\n"
           f"def allPieces : List Piece := {allp}\n\n"
           f"/-- The breakpoints after `0`. -/\ndef rayBreaks : List ℚ := {bpl}\n\n"
           f"{allok}\n"
           f"theorem allPieces_cover : sortedFrom 0 rayBreaks = true ∧\n"
           f"    allPieces.map Piece.I = itvsOf 0 rayBreaks := by\n  decide +kernel\n\nend P6.Skel\n")
    open(os.path.join(out, "RayData.lean"), "w").write(agg)
    print("wrote", len(chunks), "chunks")


if __name__ == "__main__":
    main()
