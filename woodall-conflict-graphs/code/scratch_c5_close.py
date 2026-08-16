"""Decisive C5 closure run: fixed profile-relaxation to sufficiency bound N=3m+1=16.
UNSAT at N=16 (with monotone downward-closure) => P_5 infeasible => no induced C5 for all N.
Generous per-N budget; logs each verdict immediately."""
import sys, time
from scratch_profile_relax import solve_profile_relax

m = 5
budget = int(sys.argv[1]) if len(sys.argv) > 1 else 3600
lo = int(sys.argv[2]) if len(sys.argv) > 2 else 11
hi = int(sys.argv[3]) if len(sys.argv) > 3 else 16
for N in range(lo, hi + 1):
    t0 = time.time()
    st, rnd = solve_profile_relax(m, N, max_rounds=100000, time_budget=budget)
    print(f"C_{m} profile-relax N={N}: {st} (rounds={rnd}, {time.time()-t0:.0f}s)", flush=True)
