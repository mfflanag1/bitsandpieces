"""Independent Presburger audit. No imports from the solver, proof, or earlier verifiers."""
import ctypes as C
from ctypes.util import find_library
from itertools import product
import json

# An affine expression is (coefficient of 1, coefficient of r).
def cost(z, who):
    return z[who], sum(z)-z[who]


def below(lhs,rhs):
    d,e=(lhs[i]-rhs[i] for i in (0,1))
    return d+2*e<=0 and e<=0


def patterns(level,who):
    found=[]
    for z in product(range(4),repeat=3):
        H,R,S=z
        if sum(z)>3 or not (H==1 or H==0 and R and S):
            continue
        if not all(below(level,cost(z,j)) for j in (1,2)):
            continue
        # Also allow deletion of the newly added uniform R. All uniform
        # additions cancel, leaving the cost of z less the price of one R.
        if all(below((cost(z,who)[0]-(t==who),cost(z,who)[1]-(t!=who)),level)
               for t in range(3) if z[t] or t==1):
            found.append(z)
    return found


class Sets:
    def __init__(self):
        path=find_library("isl")
        if not path:
            path="/opt/homebrew/opt/isl/lib/libisl.dylib"
        self.lib=C.CDLL(path)
        P=C.c_void_p
        for name,ret,args in [
            ("isl_ctx_alloc",P,[]),("isl_ctx_free",None,[P]),
            ("isl_set_read_from_str",P,[P,C.c_char_p]),("isl_set_subtract",P,[P,P]),
            ("isl_set_is_empty",C.c_int,[P]),("isl_set_sample_point",P,[P]),
            ("isl_point_to_str",P,[P]),("isl_point_free",P,[P]),
            ("isl_set_free",P,[P]),("isl_version",C.c_char_p,[])]:
            f=getattr(self.lib,name)
            f.restype,f.argtypes=ret,args
        self.ctx=self.lib.isl_ctx_alloc()
        self.free=C.CDLL(None).free
        self.free.argtypes=[P]
        self.free.restype=None

    def read(self,s):
        obj=self.lib.isl_set_read_from_str(self.ctx,s.encode())
        if not obj: raise RuntimeError(s)
        return obj

    def gap(self,target,systems):
        rest=self.read(target)
        for system in systems:
            rest=self.lib.isl_set_subtract(rest,self.read(system))
            if not rest: raise RuntimeError("integer set subtraction failed")
        empty=self.lib.isl_set_is_empty(rest)
        if empty==1:
            self.lib.isl_set_free(rest)
            return None
        if empty!=0: raise RuntimeError("integer emptiness check failed")
        point=self.lib.isl_set_sample_point(rest)
        buf=self.lib.isl_point_to_str(point)
        answer=C.string_at(buf).decode()
        self.free(buf)
        self.lib.isl_point_free(point)
        return answer


def inventory(A,B,pair=True):
    # Project the integer multiplicity of EACH candidate bundle, not group
    # shares or aggregate capacity bounds. Every output coordinate is exact.
    zs=A+B
    names=[f"t{i}" for i in range(len(zs))]
    def expr(weights):
        return " + ".join(f"{w}*{k}" for w,k in zip(weights,names) if w) or "0"
    eq=[f"g={expr([1]*len(A)+[0]*len(B))}",f"j={expr([0]*len(A)+[1]*len(B))}"]
    for i,lhs in enumerate(("g+j-s","l+s" if pair else "l","v+s" if pair else "v")):
        eq.append(f"{lhs}={expr([z[i] for z in zs])}")
    eq.extend(f"{k}>=0" for k in names)
    return "{ [g,j,s,l,v] : exists ("+",".join(names)+" : "+" and ".join(eq)+") }"


def audit():
    isl=Sets()
    bands=[(patterns((d,1),1),patterns((d,1),2)) for d in (0,1)]
    # Generic domain, not the choice of i,c,f in the manuscript.
    target=("{ [g,j,s,l,v] : g>=1 and j>=1 and 1<=s<=g and 0<=v<j and "
            "0<=l<g+j and (l<=2*g or l<3*g-s) }")
    main=isl.gap(target,[inventory(A,B) for A,B in bands])
    # If the expensive foreign slot is suppressed, the former proof strategy
    # loses inventories. Save a point to establish that the audit detects it.
    control="{ [g,j,s,l,v] : g=4 and j=6 and s=1 and l=9 and v=1 }"
    weakened=isl.gap(control,[inventory(A,[z for z in B if z!=(1,1,0)]) for A,B in bands])
    # In the old small-h proof the last two cases can be checked directly
    # against native-only one/two or two/three loads and the actual band table.
    old=("{ [g,j,s,l,v] : g>=j>=1 and 1<=g+j-s<=j and g<l<2*g and j<=v<2*j "
         "and g+j-s+l+v>2*(g+j) }")
    options=[inventory(A,B,pair=False) for A,B in bands]
    for left,right in product((1,2),repeat=2):
        A=[(1,0,0),(0,left,0),(0,left+1,0)]
        B=[(1,0,0),(0,0,right),(0,0,right+1)]
        options.append(inventory(A,B,pair=False))
    small=isl.gap(old,options)
    if main is not None or small is not None or weakened is None:
        raise ValueError((main,small,weakened))
    result=dict(library=isl.lib.isl_version().decode().strip(),bounds="unbounded integers",
                mixed_uncovered=main,small_h_central_uncovered=small,
                without_foreign_HR_uncovered_point=weakened,
                coordinate_order=["g","j","s","l","v"],lower=bands[0],upper=bands[1],
                result="pass")
    isl.lib.isl_ctx_free(isl.ctx)
    return result


if __name__=="__main__":
    print(json.dumps(audit(),indent=2))
