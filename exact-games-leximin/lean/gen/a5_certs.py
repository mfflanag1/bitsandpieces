# Exactness certificates for Example A.5 (v and the bumped v'), via z3 exact LP.
from fractions import Fraction as F
from itertools import combinations
import z3, json, sys
n=5; T=660
vals = {
    (1,2):106, (1,3):136, (1,2,3):136, (1,4):161, (1,2,4):161, (3,4):176,
    (2,3,4):176, (1,3,4):297, (1,2,3,4):297, (1,5):242, (1,2,5):242,
    (3,5):242, (2,3,5):242, (1,3,5):393, (1,2,3,5):484, (4,5):176,
    (2,4,5):176, (1,4,5):418, (1,2,4,5):418, (3,4,5):418, (2,3,4,5):418,
    (1,3,4,5):534,
}
coals=[c for k in range(1,n+1) for c in combinations(range(1,n+1),k)]
def mk(b):
    def v(C):
        C=tuple(sorted(C))
        if C==tuple(range(1,n+1)): return T
        x=vals.get(C,0)
        if b and C==(1,3,4,5): x+=20
        return x
    return v
def fr(m,var):
    r=m[var]; return F(r.numerator_as_long(), r.denominator_as_long())
out={}
for b in (False,True):
    v=mk(b); certs={}
    for c in coals:
        o=z3.Optimize(); x={i:z3.Real(f"x{i}") for i in range(1,n+1)}
        o.add(z3.Sum(list(x.values()))==T)
        for d in coals: o.add(z3.Sum([x[i] for i in d])>=v(d))
        o.minimize(z3.Sum([x[i] for i in c]))
        assert o.check()==z3.sat
        sol=[fr(o.model(),x[i]) for i in range(1,n+1)]
        assert sum(sol[i-1] for i in c)==v(c)
        certs[c]=[str(s) for s in sol]
    out['bumped' if b else 'base']={",".join(map(str,k)):vv for k,vv in certs.items()}
json.dump(out,open(sys.argv[1],'w'),indent=1)
print("ok")
