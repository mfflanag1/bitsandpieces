import random, sys
from search import run_random
seed = int(sys.argv[1])
# larger n, mix of simple (max_parallel=1) and multi
stats = run_random(n_values=[8,9,10,11], trials_per=250, ps=[0.35,0.5,0.65,0.8],
                   max_parallel=3, seed=seed)
print("SEED", seed, "tested", stats["tested"], "tau>=3", stats["tau_ge3"],
      "nearmiss", len(stats["near_misses"]), "cex", len(stats["counterexamples"]))
