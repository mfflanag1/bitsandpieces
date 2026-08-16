import random
from verifier import Digraph, min_dicut, all_dicuts
from search import random_dag, greedy_pack, analyze
from structured import gluing_search, test
from verifier import pack_exists

# collect near-miss gadgets: greedy < tau but exact packs, small n
rng = random.Random(3)
gadgets = []
seen = set()
tries = 0
while len(gadgets) < 24 and tries < 40000:
    tries += 1
    n = rng.choice([5,6,7])
    D = random_dag(n, rng.uniform(0.4,0.75), rng.randint(1,3), rng)
    if D.m < 3: continue
    tau,_ = min_dicut(D)
    if tau==float('inf') or tau<3: continue
    dc = all_dicuts(D)
    tau=int(tau)
    g = greedy_pack(D, dc)
    if g < tau and pack_exists(D, tau, dc):
        key = (D.n, tuple(sorted(D.arcs)))
        if key in seen: continue
        seen.add(key)
        gadgets.append(D)
print(f"collected {len(gadgets)} near-miss gadgets")

hits = gluing_search(gadgets)
print("gluing hits:", len(hits))
