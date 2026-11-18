"""G2(d) two-agent-type finite-domain counterexample search and certification."""
import argparse
from contextlib import redirect_stdout
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import time

from g2d_verify import check, digest, interval, ratios, CADICAL, DRAT

W = Path(__file__).resolve().parent


def canonical(mult, counts, first):
    n = len(counts[0])
    profiles = [tuple(counts[t][j] for t in range(4)) for j in range(n)]
    profiles = sorted(profiles[:first])+sorted(profiles[first:])
    return "".join(str(i)*profile[t] for t in range(4) for i,profile in enumerate(profiles))


def fallback(n, first, m, folder):
    pending = (folder/"pending.tsv").read_text().splitlines()
    if not pending:
        return 0
    from efx_check import efx_cpsat
    from cnf_oracle import solve
    cheap = [frozenset(), frozenset(range(first)), frozenset(range(first,n)), frozenset(range(n))]
    grid = ratios(n,m)
    memo = {}
    extra = 0
    with (folder/"witnesses.tsv").open("a") as pool, (folder/"fallback.log").open("a") as log:
        for line in pending:
            a,b,c,d,ix = map(int,line.split())
            mult = (a,b,c,d)
            r = grid[ix]
            if any(lo<=r and (hi is None or r<=hi) for lo,hi in memo.get(mult,[])):
                continue
            status, counts = efx_cpsat(cheap,mult,n,r.numerator,r.denominator,time_limit=15,workers=1)
            if status == "EFX":
                labels = canonical(mult,counts,first)
            else:
                costs = [[r.denominator if i in cheap[t] else r.numerator for t in range(4)
                          for _ in range(mult[t])] for i in range(n)]
                owners, steps, cuts = solve(costs, seed=407)
                print(mult,str(r),status,"second oracle models",steps,"cuts",cuts,file=log,flush=True)
                if owners is None:
                    (folder/"candidate.json").write_text(json.dumps(dict(costs=costs,n=n,m=m,
                        mult=mult,ratio=str(r),cp_status=status,pysat_no_witness=True))+"\n")
                    raise RuntimeError(f"Candidate in {folder}; requires independent static DRAT certification")
                labels = "".join(map(str,owners))
            exact = interval(n,first,mult,[int(x) for x in labels])
            if exact is None or not (exact[0]<=r and (exact[1] is None or r<=exact[1])):
                raise RuntimeError("Fallback produced invalid witness")
            print(*mult,labels,file=pool,flush=True)
            memo.setdefault(mult,[]).append(exact)
            extra += 1
    return extra


def run(n,first,m,root):
    folder = root/f"n{n}-m{m}-a{first}"
    folder.mkdir(parents=True,exist_ok=True)
    args=[str(W/"g2d_generate"),str(n),str(first),str(m), str(folder/"witnesses.tsv"),
          str(folder/"pending.tsv")]
    args.extend(f"{r.numerator}/{r.denominator}" for r in ratios(n,m))
    start=time.monotonic()
    with (folder/"generator.log").open("a") as f:
        subprocess.run(args,stdout=f,stderr=subprocess.STDOUT,check=True)
    adds=fallback(n,first,m,folder)
    result=check(n,first,m,folder)
    print(n,first,m,"witnesses",result["witness_rows"],"finite selectors",
          result["covered_finite_selectors"],"fallback additions",adds,
          "seconds",round(time.monotonic()-start,2),flush=True)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("calibrate","search"))
    args=parser.parse_args()
    if args.mode=="calibrate":
        cells=[(3,1,6),(4,2,8)]
        root=W/"g2d_calibration"
    else:
        cells=[(n,a,m) for n in (6,7) for m in range(2*n+1,2*n+7)
               for a in range(1,n//2+1)]
        root=W/"g2d"
    root.mkdir(exist_ok=True)
    results=[run(*cell,root) for cell in cells]
    print("Verification complete",flush=True)
    result=dict(mode=args.mode,group_sweeps=len(results),
                compositions=sum(r["compositions"] for r in results),
                selectors=sum(r["covered_finite_selectors"] for r in results),
                continuous_coverage=sum(r["compositions_covered_continuously_for_all_r_ge_2"]
                                        for r in results),
                witnesses=sum(r["witness_rows"] for r in results),
                drat_verified=len(results),
                hashes={p.name:digest(p) for p in [W/"g2d_generate.cpp",W/"g2d_generate",
                       W/"g2d_verify.py",Path(__file__),CADICAL,DRAT]},
                runtime=dict(python=sys.version,
                             clang=subprocess.check_output(["clang++","--version"],text=True).splitlines()[0],
                             cadical=subprocess.check_output([str(CADICAL),"--version"],text=True).strip()),
                cells=results)
    (root/"summary.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main()
