import sys
import pm_sat
from pm_enum import set_partitions


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def all_partitions_masks(m):
    parts = []
    def rec(i, blocks):
        if i == m:
            parts.append([sum(1 << x for x in b) for b in blocks]); return
        for b in blocks:
            b.append(i); rec(i+1, blocks); b.pop()
        blocks.append([i]); rec(i+1, blocks); blocks.pop()
    rec(0, [])
    return parts


def part_key(partition):
    return tuple(sorted(partition))


def main():
    actual = all_partitions_masks(7)
    expected = list(set_partitions(7))
    require(len(actual) == 877, "no-dedup generator did not return Bell(7)=877")
    require(
        len({part_key(partition) for partition in actual}) == len(actual),
        "no-dedup generator returned a duplicate partition",
    )
    require(
        {part_key(partition) for partition in actual}
        == {part_key(partition) for partition in expected},
        "no-dedup generator differs from the independent set-partition generator",
    )
    pm_sat.dedup_partitions = all_partitions_masks
    result = pm_sat.decide(7, solver_name="g3", verbose=True)
    print("NODEDUP-7 FINAL:", result)
    require(result[0] == "INFEASIBLE", "P7 no-dedup replay was not INFEASIBLE")


if __name__ == "__main__":
    main()
