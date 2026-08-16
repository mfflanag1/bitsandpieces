"""Cross-check a P_m verdict under multiple independent SAT solvers (guardrail:
UNSAT is suspect until cross-checked). Builds the guarded relaxation encoding once,
solves it with each named solver, and reports agreement. On SAT, independently
validates the model on H_m."""
import sys, time
from pysat.solvers import Solver
from pm_decider import RelaxEncoder
from validate_model import validate


def run(m, N, solvers, induced=True):
    print(f"=== C_{m} profile-relaxation N={N} induced={induced} ===", flush=True)
    t0 = time.time()
    enc = RelaxEncoder(m, N, symbreak=True)
    enc.build_eager_tau()
    if induced:
        enc.build_eager_induced()
    print(f"  built {len(enc.clauses)} clauses in {time.time()-t0:.1f}s", flush=True)
    verdicts = {}
    for name in solvers:
        t1 = time.time()
        s = Solver(name=name, bootstrap_with=enc.clauses)
        sat = s.solve()
        dt = time.time() - t1
        verdicts[name] = 'SAT' if sat else 'UNSAT'
        print(f"  [{name}] {verdicts[name]}  ({dt:.1f}s)", flush=True)
        if sat:
            model = s.get_model()
            validate(enc, model, m, N)
        s.delete()
    agree = len(set(verdicts.values())) == 1
    print(f"  AGREEMENT: {agree}  verdicts={verdicts}", flush=True)
    return verdicts


if __name__ == "__main__":
    m = int(sys.argv[1])
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 2 * m + 1
    solvers = sys.argv[3].split(",") if len(sys.argv) > 3 else \
        ["glucose42", "cadical153", "minisat22"]
    run(m, N, solvers)
