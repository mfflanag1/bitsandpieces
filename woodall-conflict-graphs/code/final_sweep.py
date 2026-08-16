import random
from verifier import Digraph, min_dicut, all_dicuts, pack_exists, pack_exists_ilp, nu
from search import random_dag

rng = random.Random(555)
tau2_tested = tau2_fail = 0
tau3_tested = tau3_fail = 0
big_tau3 = 0
for _ in range(20000):
    n = rng.choice([6,7,8,9,10,11,12])
    D = random_dag(n, rng.uniform(0.3,0.85), rng.randint(1,3), rng)
    if D.m < 2: continue
    tau,_ = min_dicut(D)
    if tau==float('inf'): continue
    tau=int(tau)
    dc = all_dicuts(D)
    if tau==2:
        tau2_tested += 1
        if not pack_exists(D,2,dc):
            tau2_fail += 1
            print("TAU2 FAIL?!", list(D.arcs))
    elif tau>=3:
        tau3_tested += 1
        if n>=8: big_tau3 += 1
        if not pack_exists(D,tau,dc):
            if not pack_exists_ilp(D,tau,dc):
                tau3_fail += 1
                print("!!! CEX tau=",tau,"n=",n,"arcs=",list(D.arcs))
print(f"tau=2 tested {tau2_tested}, packing failures {tau2_fail}")
print(f"tau>=3 tested {tau3_tested} (n>=8: {big_tau3}), counterexamples {tau3_fail}")
