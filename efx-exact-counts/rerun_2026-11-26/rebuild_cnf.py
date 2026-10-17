import sys, hashlib
from pathlib import Path
root = Path(sys.argv[1]); out = Path(sys.argv[2])
sys.path.insert(0, str(root / 'repro/countcegar_k4'))
sys.path.insert(0, str(root))
import check_sat
raw, pool, _ = check_sat.load_pool_snapshot(root / "results/countpool_K4_complete.json")
cnf, *_ = check_sat.build_master(pool)
cnf.to_file(str(out))
print(hashlib.sha256(out.read_bytes()).hexdigest(), out.stat().st_size)
