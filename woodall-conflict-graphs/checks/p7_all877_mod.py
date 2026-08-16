"""P7 with the D7 symmetry reduction OFF, using the modular generator family
(gen_order='mod', the setting of the P5/P7/P9 sweeps). Every one of the
Bell(7) = 877 set partitions of Z_7 is solved; no quotient is used.

Run from code/perfection2 (needs pm_sat.py, pm_enum.py next to it):
    python ../../checks/p7_all877_mod.py
"""
import sys
import time

import pm_sat
from pm_enum import set_partitions


def all_partitions_masks(m):
    parts = []

    def rec(i, blocks):
        if i == m:
            parts.append([sum(1 << x for x in b) for b in blocks])
            return
        for b in blocks:
            b.append(i); rec(i + 1, blocks); b.pop()
        blocks.append([i]); rec(i + 1, blocks); blocks.pop()

    rec(0, [])
    return parts


def main():
    parts = all_partitions_masks(7)
    keys = {tuple(sorted(p)) for p in parts}
    if len(parts) != 877 or len(keys) != 877:
        raise SystemExit("generator did not return Bell(7) = 877 distinct partitions")
    if keys != {tuple(sorted(p)) for p in set_partitions(7)}:
        raise SystemExit("generator differs from pm_enum.set_partitions")
    t0 = time.time()
    counts = {}
    models = 0
    for i, blocks in enumerate(parts):
        inst = pm_sat.PmInstance(7, blocks, solver_name="g3", gen_order="mod")
        status, info = inst.solve()
        counts[status] = counts.get(status, 0) + 1
        models += info.get("models", 0) if isinstance(info, dict) else 0
        if status != "INFEASIBLE":
            print("NON-INFEASIBLE partition", i, blocks, status, info)
        if (i + 1) % 100 == 0:
            print(f"[{i + 1}/877] {counts} t={time.time() - t0:.0f}s", flush=True)
    print(f"P7 all 877 partitions, gen_order=mod, no symmetry reduction: {counts}, "
          f"models reaching exact checker: {models}, {time.time() - t0:.0f}s")
    return 0 if counts == {"INFEASIBLE": 877} else 1


if __name__ == "__main__":
    sys.exit(main())
