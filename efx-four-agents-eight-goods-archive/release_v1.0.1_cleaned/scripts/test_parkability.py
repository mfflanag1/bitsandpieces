#!/usr/bin/env python3
"""Differential tests for the exact parkability workbench."""

from __future__ import annotations

import contextlib
import hashlib
import io
import itertools
import json
import random
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

try:
    from . import (
        core,
        fast_count,
        independent,
        lra_master,
        master,
        run_cegar,
        run_efx_lra_cegar,
        run_lra_cegar,
    )
except ImportError:
    import core
    import fast_count
    import independent
    import lra_master
    import master
    import run_cegar
    import run_efx_lra_cegar
    import run_lra_cegar


ROOT = Path(__file__).resolve().parents[2]


def triple_key(triple: core.Triple) -> independent.Triple:
    return triple.floater, tuple(triple.base_owner), triple.host


def compare_enumerators(values: list[list[int]], label: str) -> int:
    base_first = independent.enumerate_base_first(values)
    completion_first = independent.enumerate_completion_first(values)
    if base_first != completion_first:
        raise AssertionError(f"{label}: independent enumeration orders disagree")

    optimized = [triple_key(triple) for triple in core.iter_parkable_triples(values)]
    repeated = [triple_key(triple) for triple in core.iter_parkable_triples(values)]
    if optimized != repeated:
        raise AssertionError(f"{label}: optimized enumeration is nondeterministic")
    if optimized != base_first:
        raise AssertionError(f"{label}: optimized and literal triple sets disagree")
    optimized_count = core.count_efx0_allocations(values)
    literal_count = independent.count_complete_efx0(values)
    if optimized_count != literal_count:
        raise AssertionError(f"{label}: optimized and literal complete counts disagree")

    for floater, owner, host in optimized:
        triple = core.Triple(floater, owner, host)
        if not core.triple_is_parkable(values, triple):
            raise AssertionError(f"{label}: enumerated triple failed core predicate")
        if not independent.is_parkable_triple(values, floater, owner, host):
            raise AssertionError(f"{label}: enumerated triple failed literal predicate")
    return len(optimized)


def test_literal_zero_semantics() -> None:
    values = [[0, 0], [1, 0]]
    if independent.is_complete_efx0(values, [0, 0]):
        raise AssertionError("zero-valued removed goods were not checked")
    base = (0, None)
    if not independent.is_removed_good_efx0(values, base, 1):
        raise AssertionError("controlled one-good base is not EFX0")
    triple = core.Triple(1, base, 0)
    if independent.is_parkable_triple(values, 1, base, 0):
        raise AssertionError("literal predicate accepted zero-sensitive parking")
    if core.triple_is_parkable(values, triple):
        raise AssertionError("core predicate accepted zero-sensitive parking")


def test_small_differential() -> tuple[int, int]:
    cases = [
        ("single_good", [[1], [0]]),
        ("zero_sensitive", [[0, 0], [1, 0]]),
        ("all_ones", [[1, 1, 1], [1, 1, 1]]),
    ]
    rng = random.Random(20260726)
    for n, m, repetitions in ((2, 2, 5), (2, 3, 5), (3, 3, 5), (3, 4, 5)):
        for index in range(repetitions):
            values = [[rng.randrange(5) for _ in range(m)] for _ in range(n)]
            cases.append((f"random_{n}_{m}_{index}", values))

    triple_total = 0
    for label, values in cases:
        triple_total += compare_enumerators(values, label)
    return len(cases), triple_total


def test_basin1_regression() -> None:
    instance = json.loads((ROOT / "results" / "tb4.json").read_text())
    values = instance["values"]
    expected = [(3, (1, 1, 0, None, 3, 2, 2, 2), host) for host in range(4)] + [
        (5, (1, 1, 0, 2, 3, None, 2, 2), 2),
        (7, (1, 1, 0, 2, 3, 2, 2, None), 2),
    ]
    expected = sorted(expected)

    independent_base = independent.enumerate_base_first(values)
    independent_completion = independent.enumerate_completion_first(values)
    optimized = [triple_key(triple) for triple in core.iter_parkable_triples(values)]
    if independent_base != expected:
        raise AssertionError("basin-1 literal base-first regression changed")
    if independent_completion != expected:
        raise AssertionError("basin-1 literal completion-first regression changed")
    if optimized != expected:
        raise AssertionError("basin-1 optimized regression changed")

    limited = [
        triple_key(triple) for triple in core.iter_parkable_triples(values, limit=3)
    ]
    if limited != expected[:3]:
        raise AssertionError("triple enumeration limit is not a stable prefix")

    recorded_base = expected[0][1]
    base_detail = core.classify_base(values, 3, recorded_base)
    certificates = json.loads(
        (ROOT / "artifacts" / "generalized_parking" / "certificates.json").read_text()
    )
    certificate = next(
        record for record in certificates["witnesses"] if record["id"] == "n4_m8_basin1"
    )
    if base_detail["base_min_efx_slack"] != 3:
        raise AssertionError("basin-1 base EFX slack changed")
    if base_detail["parking_slack_matrix"] != certificate["parking_slack_matrix"]:
        raise AssertionError("basin-1 parking slack matrix changed")
    if base_detail["parkable_hosts"] != [0, 1, 2, 3]:
        raise AssertionError("basin-1 recorded base lost a parking")

    report = core.landscape(values, sample_limit=10)
    if not report["exhaustive"]:
        raise AssertionError("basin-1 landscape unexpectedly stopped early")
    if report["deletion_allocations_checked"] != 8 * 4**7:
        raise AssertionError("basin-1 deletion universe was not exhausted")
    if report["parkable_triple_count"] != 6:
        raise AssertionError("basin-1 parkable triple count changed")
    if report["complete_efx0_count"] != 4:
        raise AssertionError("basin-1 complete EFX0 count changed")
    if independent.count_complete_efx0(values) != 4:
        raise AssertionError("basin-1 literal complete EFX0 count changed")
    if (
        list(independent.count_removed_good_efx0_bases(values))
        != report["efx0_base_count_by_floater"]
    ):
        raise AssertionError("basin-1 literal deletion-base counts changed")
    if [
        core.validate_triple(raw, 4, 8).to_dict() for raw in report["triple_sample"]
    ] != [core.Triple(*triple).to_dict() for triple in expected]:
        raise AssertionError("basin-1 landscape sample changed")

    completions = {
        tuple(
            host if good == floater else owner for good, owner in enumerate(base_owner)
        )
        for floater, base_owner, host in expected
    }
    if len(completions) != 4:
        raise AssertionError("six basin-1 triples no longer encode four completions")

    invalid = core.Triple(0, (None, 0, 0, 0, 0, 0, 0, 0), 0)
    if core.triple_is_parkable(values, invalid):
        raise AssertionError("invalid basin-1 control passed the core predicate")
    if independent.is_parkable_triple(
        values, invalid.floater, invalid.base_owner, invalid.host
    ):
        raise AssertionError("invalid basin-1 control passed the literal predicate")


def test_master_cuts() -> int:
    values = json.loads((ROOT / "results" / "tb4.json").read_text())["values"]
    triples = [
        core.Triple(3, (1, 1, 0, None, 3, 2, 2, 2), host) for host in range(4)
    ] + [
        core.Triple(5, (1, 1, 0, 2, 3, None, 2, 2), 2),
        core.Triple(7, (1, 1, 0, 2, 3, 2, 2, None), 2),
    ]
    for triple in triples:
        fixed = master.ParkabilityMaster(4, 8, 1, 60, fixed_values=values)
        if not fixed.add_triple(triple):
            raise AssertionError("fresh valid triple was treated as a duplicate")
        if fixed.add_triple(triple) or fixed.pool_size != 1:
            raise AssertionError("master triple deduplication failed")
        result = fixed.solve(time_limit_s=10)
        if result.status != "UNSAT":
            raise AssertionError(f"valid fixed triple cut returned {result.status}")

    invalid = core.Triple(0, (None, 0, 0, 0, 0, 0, 0, 0), 0)
    fixed = master.ParkabilityMaster(4, 8, 1, 60, fixed_values=values)
    fixed.add_triple(invalid)
    result = fixed.solve(time_limit_s=10)
    if result.status != "SAT":
        raise AssertionError(f"invalid fixed triple cut returned {result.status}")
    if result.values != tuple(tuple(row) for row in values):
        raise AssertionError("fixed-value master decoded a different matrix")

    tiny = master.ParkabilityMaster(2, 1, 1, 1)
    if tiny.solve(time_limit_s=10).status != "SAT":
        raise AssertionError("empty tiny K=1 master is not SAT")
    only_matrix_triple = core.Triple(0, (None,), 0)
    if not independent.is_parkable_triple(
        [[1], [1]],
        only_matrix_triple.floater,
        only_matrix_triple.base_owner,
        only_matrix_triple.host,
    ):
        raise AssertionError("tiny K=1 control triple is not parkable")
    tiny.add_triple(only_matrix_triple)
    if tiny.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("tiny K=1 valid cut did not close the master")

    exhaustive = 0
    for flat in itertools.product((1, 2), repeat=4):
        small_values = [list(flat[:2]), list(flat[2:])]
        for floater in range(2):
            other = 1 - floater
            for owner in range(2):
                base_owner: list[int | None] = [None, None]
                base_owner[other] = owner
                for host in range(2):
                    triple = core.Triple(floater, tuple(base_owner), host)
                    expected_valid = independent.is_parkable_triple(
                        small_values,
                        floater,
                        base_owner,
                        host,
                    )
                    fixed = master.ParkabilityMaster(
                        2,
                        2,
                        1,
                        2,
                        fixed_values=small_values,
                    )
                    fixed.add_triple(triple)
                    encoded_valid = fixed.solve(time_limit_s=10).status == "UNSAT"
                    if encoded_valid != expected_valid:
                        raise AssertionError(
                            (
                                "fixed triple cut mismatch",
                                small_values,
                                triple,
                                expected_valid,
                            )
                        )
                    exhaustive += 1
    return len(triples) + 2 + exhaustive


def test_lra_master() -> int:
    values = json.loads((ROOT / "results" / "tb4.json").read_text())["values"]
    valid = core.Triple(3, (1, 1, 0, None, 3, 2, 2, 2), 0)
    invalid = core.Triple(0, (None, 0, 0, 0, 0, 0, 0, 0), 0)

    fixed = lra_master.ParkabilityLRAMaster(4, 8, fixed_values=values)
    fixed.add_triple(valid)
    if fixed.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("valid triple did not exclude its fixed rational matrix")

    fixed = lra_master.ParkabilityLRAMaster(4, 8, fixed_values=values)
    fixed.add_triple(invalid)
    solved = fixed.solve(time_limit_s=10)
    if solved.status != "SAT" or solved.values != tuple(map(tuple, values)):
        raise AssertionError("invalid LRA triple excluded or changed its fixed matrix")

    valid_completion = tuple(
        valid.host if good == valid.floater else owner
        for good, owner in enumerate(valid.base_owner)
    )
    fixed = lra_master.ParkabilityLRAMaster(4, 8, fixed_values=values)
    fixed.add_complete_allocation(valid_completion)
    if fixed.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("valid complete allocation did not exclude its matrix")

    invalid_completion = (0,) * 8
    if independent.is_complete_efx0(values, invalid_completion):
        raise AssertionError("LRA invalid-completion control unexpectedly became EFX0")
    fixed = lra_master.ParkabilityLRAMaster(4, 8, fixed_values=values)
    fixed.add_complete_allocation(invalid_completion)
    solved = fixed.solve(time_limit_s=10)
    if solved.status != "SAT" or solved.values != tuple(map(tuple, values)):
        raise AssertionError("invalid complete allocation excluded its fixed matrix")

    universal = lra_master.ParkabilityLRAMaster(
        2,
        2,
        exclude_universal_min=True,
        fixed_values=[[1, 1], [1, 2]],
    )
    if universal.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("universal-minimum LRA case cut was not enforced")

    nonuniversal = lra_master.ParkabilityLRAMaster(
        2,
        2,
        exclude_universal_min=True,
        fixed_values=[[1, 2], [2, 1]],
    )
    solved = nonuniversal.solve(time_limit_s=10)
    if solved.status != "SAT" or solved.values != ((1, 2), (2, 1)):
        raise AssertionError("no-universal-minimum matrix was lost or decoded incorrectly")

    peelable = lra_master.ParkabilityLRAMaster(
        4,
        8,
        exclude_peelable=True,
        fixed_values=[[100, 1, 1, 1, 1, 1, 1, 1]] * 4,
    )
    if peelable.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("peelable-good LRA case cut was not enforced")

    nonpeelable_values = json.loads((ROOT / "results" / "tb4.json").read_text())[
        "values"
    ]
    nonpeelable = lra_master.ParkabilityLRAMaster(
        4,
        8,
        exclude_peelable=True,
        fixed_values=nonpeelable_values,
    )
    if nonpeelable.solve(time_limit_s=10).status != "SAT":
        raise AssertionError("nonpeelable matrix was lost by the LRA case cut")

    repeated = lra_master.ParkabilityLRAMaster(
        4,
        8,
        require_pairwise_distinct_rows=True,
        fixed_values=[nonpeelable_values[0]] * 4,
    )
    if repeated.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("repeated normalized rows survived the distinct-row cut")

    distinct = lra_master.ParkabilityLRAMaster(
        4,
        8,
        require_pairwise_distinct_rows=True,
        fixed_values=nonpeelable_values,
    )
    if distinct.solve(time_limit_s=10).status != "SAT":
        raise AssertionError("pairwise-distinct normalized rows were lost")

    favorite_match = lra_master.ParkabilityLRAMaster(
        4,
        8,
        require_favorite_hall_deficiency=True,
        fixed_values=[
            [9, 1, 1, 1, 1, 1, 1, 1],
            [1, 9, 1, 1, 1, 1, 1, 1],
            [1, 1, 9, 1, 1, 1, 1, 1],
            [1, 1, 1, 9, 1, 1, 1, 1],
        ],
    )
    if favorite_match.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("favorite-good matching survived the Hall cut")

    favorite_deficient = lra_master.ParkabilityLRAMaster(
        4,
        8,
        require_favorite_hall_deficiency=True,
        fixed_values=nonpeelable_values,
    )
    if favorite_deficient.solve(time_limit_s=10).status != "SAT":
        raise AssertionError("favorite-Hall-deficient matrix was lost")

    boxed = lra_master.ParkabilityLRAMaster(2, 2)
    boxed.add_normalized_box([[1, 3], [3, 1]], Fraction(1, 100))
    solved = boxed.solve(time_limit_s=10)
    if solved.status != "SAT" or solved.values is None:
        raise AssertionError("nonempty normalized LRA box was lost")
    for row, center in zip(solved.values, ((1, 3), (3, 1))):
        for value, midpoint in zip(row, center):
            if abs(Fraction(value, sum(row)) - Fraction(midpoint, 4)) > Fraction(
                1, 100
            ):
                raise AssertionError("decoded LRA box model lies outside its bounds")

    ordered = lra_master.ParkabilityLRAMaster(
        2, 2, symmetry="double_lex", fixed_values=[[2, 1], [1, 2]]
    )
    reversed_rows = lra_master.ParkabilityLRAMaster(
        2, 2, symmetry="double_lex", fixed_values=[[1, 2], [2, 1]]
    )
    if (
        ordered.solve(time_limit_s=10).status != "SAT"
        or reversed_rows.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("exact-real DoubleLex ordering is inconsistent")

    covered = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[1, 2, 3], [2, 1, 3]]
    )
    covered.add_minimum_cover([0, 1])
    uncovered = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[3, 1, 2], [3, 2, 1]]
    )
    uncovered.add_minimum_cover([0])
    if (
        covered.solve(time_limit_s=10).status != "SAT"
        or uncovered.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("minimum-cover LRA constraint is inconsistent")

    patterned = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[1, 2, 3], [2, 1, 3]]
    )
    patterned.add_minimum_pattern([0, 1])
    wrong_pattern = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[1, 2, 3], [2, 1, 3]]
    )
    wrong_pattern.add_minimum_pattern([1, 0])
    if (
        patterned.solve(time_limit_s=10).status != "SAT"
        or wrong_pattern.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("minimum-pattern LRA constraint is inconsistent")

    favorite_patterned = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[3, 2, 1], [1, 3, 2]]
    )
    favorite_patterned.add_strict_favorite_pattern([0, 1])
    wrong_favorite_pattern = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[3, 2, 1], [1, 3, 2]]
    )
    wrong_favorite_pattern.add_strict_favorite_pattern([1, 0])
    if (
        favorite_patterned.solve(time_limit_s=10).status != "SAT"
        or wrong_favorite_pattern.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("strict-favorite LRA pattern is inconsistent")

    stabilized = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[3, 2, 1], [3, 1, 2]]
    )
    stabilized.add_strict_favorite_pattern([0, 0])
    stabilized.add_favorite_pattern_stabilizer([0, 0])
    unstabilized_order = lra_master.ParkabilityLRAMaster(
        2, 3, fixed_values=[[3, 1, 2], [3, 2, 1]]
    )
    unstabilized_order.add_strict_favorite_pattern([0, 0])
    unstabilized_order.add_favorite_pattern_stabilizer([0, 0])
    if (
        stabilized.solve(time_limit_s=10).status != "SAT"
        or unstabilized_order.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("favorite-pattern stabilizer is inconsistent")

    ranked = lra_master.ParkabilityLRAMaster(
        2, 4, fixed_values=[[4, 3, 2, 1], [4, 1, 3, 2]]
    )
    ranked.add_strict_ranking_prefixes([(0, 1), (0, 2)])
    wrong_ranking = lra_master.ParkabilityLRAMaster(
        2, 4, fixed_values=[[4, 3, 2, 1], [4, 1, 3, 2]]
    )
    wrong_ranking.add_strict_ranking_prefixes([(0, 2), (0, 1)])
    if (
        ranked.solve(time_limit_s=10).status != "SAT"
        or wrong_ranking.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("strict ranking-prefix constraints are inconsistent")

    rank_stabilized = lra_master.ParkabilityLRAMaster(
        2, 4, fixed_values=[[4, 3, 2, 1], [4, 3, 1, 2]]
    )
    rank_stabilized.add_strict_ranking_prefixes([(0, 1), (0, 1)])
    rank_stabilized.add_ranking_prefix_stabilizer([(0, 1), (0, 1)])
    wrong_rank_order = lra_master.ParkabilityLRAMaster(
        2, 4, fixed_values=[[4, 3, 1, 2], [4, 3, 2, 1]]
    )
    wrong_rank_order.add_strict_ranking_prefixes([(0, 1), (0, 1)])
    wrong_rank_order.add_ranking_prefix_stabilizer([(0, 1), (0, 1)])
    if (
        rank_stabilized.solve(time_limit_s=10).status != "SAT"
        or wrong_rank_order.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("ranking-prefix stabilizer is inconsistent")

    bottom = lra_master.ParkabilityLRAMaster(
        2, 4, fixed_values=[[1, 2, 3, 4], [2, 1, 4, 3]]
    )
    bottom.add_bottom_set([0, 1])
    wrong_bottom = lra_master.ParkabilityLRAMaster(
        2, 4, fixed_values=[[1, 3, 2, 4], [2, 1, 4, 3]]
    )
    wrong_bottom.add_bottom_set([0, 1])
    if (
        bottom.solve(time_limit_s=10).status != "SAT"
        or wrong_bottom.solve(time_limit_s=10).status != "UNSAT"
    ):
        raise AssertionError("bottom-set LRA constraint is inconsistent")

    efx_partition = ((0, 1), (2, 3), (4,), (5, 6, 7))
    partitioned = lra_master.ParkabilityLRAMaster(
        4,
        8,
        fixed_values=values,
    )
    partitioned.add_partition_obstruction(efx_partition)
    if partitioned.solve(time_limit_s=10).status != "UNSAT":
        raise AssertionError("EFX-admitting partition was not excluded")

    activated = lra_master.ParkabilityLRAMaster(
        4,
        8,
        fixed_values=values,
    )
    partition_activation = lra_master.z3.Bool("partition_activation_control")
    activated.add_partition_obstruction(
        efx_partition,
        activation=partition_activation,
    )
    if (
        activated.solver.check() != lra_master.z3.sat
        or activated.solver.check(partition_activation) != lra_master.z3.unsat
    ):
        raise AssertionError("partition activation literal is not exact")

    no_efx_partition = ((0, 1), (2, 3), (4, 5), (6, 7))
    partitioned = lra_master.ParkabilityLRAMaster(
        4,
        8,
        fixed_values=values,
    )
    partitioned.add_partition_obstruction(no_efx_partition)
    if partitioned.solve(time_limit_s=10).status != "SAT":
        raise AssertionError("Hall-deficient partition obstruction was lost")
    return 33


def test_fast_count() -> int:
    evaluator = fast_count.FastParkability()
    instances = [json.loads((ROOT / "results" / "tb4.json").read_text())["values"]]
    rng = random.Random(20260729)
    instances.extend(
        [[rng.randrange(1, 8) for _ in range(8)] for _ in range(4)]
        for _ in range(3)
    )
    for values in instances:
        fast = evaluator.landscape(values)
        exact = core.landscape(values, sample_limit=0, include_complete_count=False)
        if fast["parkable_triple_count"] != exact["parkable_triple_count"]:
            raise AssertionError("vectorized and core parkability counts disagree")
        if [
            sum(row)
            for row in fast["parkable_triple_count_by_floater_host"]
        ] != exact["parkable_triple_count_by_floater"]:
            raise AssertionError("vectorized floater counts disagree")
        if [
            sum(fast["parkable_triple_count_by_floater_host"][floater][host]
                for floater in range(8))
            for host in range(4)
        ] != exact["parkable_triple_count_by_host"]:
            raise AssertionError("vectorized host counts disagree")
        complete = evaluator.complete_efx0_landscape(values)
        literal_complete = independent.count_complete_efx0(values)
        if complete["complete_efx0_count"] != literal_complete:
            raise AssertionError("vectorized and literal complete-EFX counts disagree")
        if sum(complete["complete_efx0_count_by_shape"].values()) != literal_complete:
            raise AssertionError("vectorized complete-EFX shape counts disagree")
    return len(instances)


def test_one_nonsingleton_certificates() -> tuple[int, int]:
    small = list(core.iter_one_nonsingleton_triples(2, 3))
    if len(small) != 12 or len(set(small)) != 12:
        raise AssertionError("small one-nonsingleton certificate count changed")
    for triple in small:
        if not independent.is_parkable_triple(
            [[1, 1, 1], [1, 1, 1]],
            triple.floater,
            triple.base_owner,
            triple.host,
        ):
            raise AssertionError("one-nonsingleton control certificate is invalid")
    target = list(core.iter_one_nonsingleton_triples(4, 8))
    if len(target) != 6_720 or len(set(target)) != 6_720:
        raise AssertionError("shape-5111 certificate count changed")
    return len(small), len(target)


def test_source_census() -> int:
    no_two_source = [
        [18, 1, 11, 52, 6, 7],
        [16, 19, 18, 21, 16, 5],
        [13, 10, 14, 20, 13, 17],
        [18, 10, 11, 19, 14, 10],
    ]
    census = core.complete_efx0_source_census(no_two_source)
    if census != (6, 52, 0, 0, 0):
        raise AssertionError(("two-source obstruction census changed", census))
    if sum(census) != independent.count_complete_efx0(no_two_source):
        raise AssertionError("source census and literal EFX count disagree")
    no_equalization_kernel = [
        [31, 18, 26, 31, 31, 45],
        [41, 7, 32, 36, 13, 42],
        [46, 41, 27, 30, 21, 50],
        [44, 29, 31, 9, 28, 45],
    ]
    second_census = core.complete_efx0_source_census(no_equalization_kernel)
    if second_census != (20, 72, 0, 0, 0):
        raise AssertionError(
            ("source-equalization obstruction census changed", second_census)
        )
    no_equalization = [
        [14, 31, 18, 26, 31, 10, 31, 45],
        [3, 41, 7, 32, 36, 1, 13, 42],
        [18, 46, 41, 27, 30, 10, 21, 50],
        [2, 44, 29, 31, 9, 8, 28, 45],
    ]
    kernel = core.bottom_pair_kernel_census(no_equalization, [0, 5])
    if kernel != {
        "efx0_count": 92,
        "source_count_census": (20, 72, 0, 0, 0),
        "two_source_allocation_count": 0,
        "source_equalization_count": 0,
    }:
        raise AssertionError(("bottom-pair kernel census changed", kernel))
    return 3


def test_threshold_cycle_normal_form() -> tuple[int, int]:
    matrix_count = 0
    allocation_count = 0
    for flat in itertools.product((1, 2), repeat=6):
        values = [flat[:3], flat[3:]]
        matrix_count += 1
        for assignment in itertools.product(range(2), repeat=3):
            if not independent.is_complete_efx0(values, assignment):
                continue
            allocation_count += 1
            result = core.threshold_cycle_normal_form(values, assignment)
            if not independent.is_complete_efx0(values, result.assignment):
                raise AssertionError("threshold-cycle endpoint is not literally EFX0")
            if any(
                right <= left
                for left, right in zip(
                    result.threshold_potential_trace,
                    result.threshold_potential_trace[1:],
                )
            ):
                raise AssertionError("threshold-cycle potential trace did not increase")
            for host, good in result.removable_pairs:
                base = list(result.assignment)
                base[good] = None
                if not independent.is_parkable_triple(values, good, base, host):
                    raise AssertionError(
                        "threshold-cycle removable pair failed literal verification"
                    )
    rotation_values = [
        [14, 13, 9, 9, 2, 1, 2, 11],
        [10, 14, 7, 7, 10, 5, 6, 12],
        [13, 2, 7, 8, 6, 2, 7, 6],
        [12, 10, 10, 14, 6, 1, 2, 3],
    ]
    rotation_start = (0, 3, 1, 2, 3, 1, 1, 2)
    rotated = core.threshold_cycle_normal_form(rotation_values, rotation_start)
    if (
        rotated.assignment != (0, 1, 2, 3, 1, 2, 2, 3)
        or rotated.rotations != ((3, 2, 1),)
        or rotated.threshold_potential_trace != (31, 42)
    ):
        raise AssertionError(("threshold-cycle directed regression changed", rotated))
    allocation_count += 1
    return matrix_count, allocation_count


def test_favorite_pair_construction() -> int:
    cases = 0
    for flat in itertools.product((1, 2), repeat=8):
        values = [flat[:4], flat[4:]]
        assignment = core.favorite_pair_allocation(values)
        favorite_sets = [
            {good for good, value in enumerate(row) if value == max(row)}
            for row in values
        ]
        matching_exists = any(
            pair[0] in favorite_sets[0] and pair[1] in favorite_sets[1]
            for pair in itertools.permutations(range(4), 2)
        )
        if (assignment is not None) != matching_exists:
            raise AssertionError("favorite-pair matching detection changed")
        if assignment is not None and not independent.is_complete_efx0(
            values, assignment
        ):
            raise AssertionError("favorite-pair construction is not EFX0")
        cases += 1
    if core.favorite_pair_allocation(
        [
            [9, 1, 1, 1, 1, 1, 1, 1],
            [1, 9, 1, 1, 1, 1, 1, 1],
            [1, 1, 9, 1, 1, 1, 1, 1],
            [1, 1, 1, 9, 1, 1, 1, 1],
        ]
    ) is None:
        raise AssertionError("four-agent favorite-pair control lost its matching")
    tb4 = json.loads((ROOT / "results" / "tb4.json").read_text())["values"]
    if core.favorite_pair_allocation(tb4) is not None:
        raise AssertionError("favorite-Hall-deficient basin unexpectedly matched")
    return cases + 2


def test_complementary_wall() -> int:
    values = [
        [3, 5492, 2694, 22602, 31736, 4, 21010, 34539],
        [348, 28272, 16010, 84861, 36138, 18, 10058, 60455],
        [372, 110006, 23178, 206395, 86612, 12994, 206519, 180484],
        [12, 36021, 17067, 145590, 48350, 2707, 148982, 73591],
    ]
    primary = {
        (host, 2, 0, 1, 2, 2, 3, 0)
        for host in range(4)
    }
    dual = {
        (0, 0, 1, 3, 0, 1, 2, 1),
        (0, 0, 1, 2, 0, 1, 3, 1),
        (0, 0, 2, 1, 0, 2, 3, 2),
        (0, 0, 3, 1, 0, 3, 2, 3),
    }
    expected_counts = (4, 4, 8, 7)
    for delta, expected_count in enumerate(expected_counts):
        perturbed = [row[:] for row in values]
        perturbed[0][1] += delta
        perturbed[0][5] -= delta
        allocations = set(core.iter_efx0_assignments(perturbed))
        if len(allocations) != expected_count:
            raise AssertionError(("complementary-wall count changed", delta))
        if delta <= 2 and not primary <= allocations:
            raise AssertionError(("primary wall family disappeared too early", delta))
        if delta >= 2 and not dual <= allocations:
            raise AssertionError(("dual wall family appeared too late", delta))

    shape_switch_base = [
        [3, 95, 100, 6, 64, 20, 23, 9],
        [28, 75, 77, 20, 74, 9, 21, 2],
        [9, 94, 4, 13, 93, 63, 3, 5],
        [21, 58, 31, 19, 96, 34, 20, 10],
    ]
    shape_switch_counts = (
        (4, Counter({"4211": 3, "5111": 1})),
        (7, Counter({"4211": 2, "5111": 5})),
        (7, Counter({"4211": 2, "5111": 5})),
        (9, Counter({"4211": 2, "5111": 7})),
        (9, Counter({"4211": 1, "5111": 8})),
        (8, Counter({"5111": 8})),
    )
    for delta, (expected_count, expected_shapes) in enumerate(
        shape_switch_counts
    ):
        shape_switch = [row[:] for row in shape_switch_base]
        shape_switch[1][0] -= delta
        shape_switch[1][2] += delta
        switched_allocations = list(core.iter_efx0_assignments(shape_switch))
        switched_shapes = Counter(
            "".join(
                map(
                    str,
                    sorted(
                        (
                            assignment.count(agent)
                            for agent in range(4)
                        ),
                        reverse=True,
                    ),
                )
            )
            for assignment in switched_allocations
        )
        if (
            len(switched_allocations) != expected_count
            or switched_shapes != expected_shapes
        ):
            raise AssertionError(("shape-switch certificate changed", delta))
    shape_switch = [row[:] for row in shape_switch_base]
    shape_switch[1][0] -= 5
    shape_switch[1][2] += 5
    if (
        run_lra_cegar.has_universal_min(shape_switch)
        or run_efx_lra_cegar.has_peelable_good(shape_switch)
        or run_efx_lra_cegar.has_repeated_normalized_rows(shape_switch)
    ):
        raise AssertionError("shape-switch certificate left the residual case")
    return len(expected_counts) + len(shape_switch_counts)


def test_partition_reduction() -> tuple[int, int]:
    partitions = list(core.iter_unlabeled_nonempty_partitions(4, 8))
    shape_counts = Counter(
        tuple(sorted(map(len, partition), reverse=True))
        for partition in partitions
    )
    expected = Counter(
        {
            (5, 1, 1, 1): 56,
            (4, 2, 1, 1): 420,
            (3, 3, 1, 1): 280,
            (3, 2, 2, 1): 840,
            (2, 2, 2, 2): 105,
        }
    )
    if shape_counts != expected or len(set(partitions)) != 1701:
        raise AssertionError(("unlabeled partition universe changed", shape_counts))

    encoded_cases = 0
    small_partitions = list(core.iter_unlabeled_nonempty_partitions(2, 3))
    for flat in itertools.product((1, 2), repeat=6):
        values = [flat[:3], flat[3:]]
        for partition in small_partitions:
            admits_efx = False
            for matching in itertools.permutations(range(2)):
                assignment = [0] * 3
                for agent, bundle in enumerate(matching):
                    for good in partition[bundle]:
                        assignment[good] = agent
                admits_efx |= independent.is_complete_efx0(values, assignment)
            for encoding in ("matching_clauses", "hall_selectors"):
                fixed = lra_master.ParkabilityLRAMaster(
                    2,
                    3,
                    fixed_values=values,
                )
                fixed.add_partition_obstruction(
                    partition,
                    encoding=encoding,
                )
                encoded = fixed.solve(time_limit_s=10).status == "UNSAT"
                if encoded != admits_efx:
                    raise AssertionError(
                        (
                            "partition-matching encoding mismatch",
                            encoding,
                            values,
                            partition,
                        )
                    )
                encoded_cases += 1
    return len(partitions), encoded_cases


def test_complete_efx_lra_pool() -> int:
    values = json.loads((ROOT / "results" / "tb4.json").read_text())["values"]
    if run_efx_lra_cegar.has_peelable_good(values):
        raise AssertionError("nonpeelable direct-EFX control changed")
    if not run_efx_lra_cegar.has_peelable_good(
        [[100, 1, 1, 1, 1, 1, 1, 1]] * 4
    ):
        raise AssertionError("peelable direct-EFX control was not detected")
    if run_efx_lra_cegar.has_repeated_normalized_rows(values):
        raise AssertionError("distinct direct-EFX control rows became proportional")
    if not run_efx_lra_cegar.has_repeated_normalized_rows([values[0]] * 4):
        raise AssertionError("repeated normalized rows were not detected")
    triple = core.Triple(3, (1, 1, 0, None, 3, 2, 2, 2), 0)
    if run_efx_lra_cegar.completion_of_triple(triple) != (
        1,
        1,
        0,
        0,
        3,
        2,
        2,
        2,
    ):
        raise AssertionError("parkable triple was imported as the wrong completion")
    selected, total, counts = run_efx_lra_cegar.select_diverse_allocations(
        values,
        10,
        set(),
    )
    if total != 4 or len(selected) != 4 or sum(counts.values()) != 4:
        raise AssertionError("complete-EFX LRA selector lost basin-1 allocations")
    if any(not independent.is_complete_efx0(values, item) for item in selected):
        raise AssertionError("complete-EFX LRA selector emitted an invalid allocation")
    with tempfile.TemporaryDirectory(prefix="complete-efx-pool-test-") as directory:
        pool_path = Path(directory) / "pool.json"
        raw_path = Path(directory) / "raw.json"
        pool_path.write_text(json.dumps(run_efx_lra_cegar.pool_document(selected)))
        if run_efx_lra_cegar.load_pool(pool_path) != selected:
            raise AssertionError("complete-EFX LRA pool did not round-trip")
        raw_path.write_text(json.dumps([list(item) for item in selected]))
        if run_efx_lra_cegar.load_allocation_import(raw_path) != selected:
            raise AssertionError("raw allocation import did not round-trip")
    return 10


def is_double_lex(values: list[list[int]]) -> bool:
    rows = [tuple(row) for row in values]
    columns = [
        tuple(values[observer][good] for observer in range(len(values)))
        for good in range(len(values[0]))
    ]
    return all(
        rows[index] >= rows[index + 1] for index in range(len(rows) - 1)
    ) and all(columns[index] >= columns[index + 1] for index in range(len(columns) - 1))


def test_double_lex() -> tuple[int, int]:
    encoded_cases = 0
    for flat in itertools.product((1, 2), repeat=4):
        values = [list(flat[:2]), list(flat[2:])]
        fixed = master.ParkabilityMaster(
            2, 2, 1, 2, symmetry="double_lex", fixed_values=values
        )
        encoded = fixed.solve(time_limit_s=10).status == "SAT"
        if encoded != is_double_lex(values):
            raise AssertionError(("DoubleLex encoding mismatch", values))
        encoded_cases += 1

    orbit_cases = 0
    for flat in itertools.product((1, 2), repeat=6):
        values = [list(flat[:3]), list(flat[3:])]
        representative = False
        for rows in itertools.permutations(range(2)):
            for columns in itertools.permutations(range(3)):
                permuted = [[values[row][good] for good in columns] for row in rows]
                if is_double_lex(permuted):
                    representative = True
                    break
            if representative:
                break
        if not representative:
            raise AssertionError(("DoubleLex orbit uncovered", values))
        orbit_cases += 1
    return encoded_cases, orbit_cases


def test_pool_and_runner() -> int:
    with tempfile.TemporaryDirectory(prefix="parkability-test-") as directory:
        root = Path(directory)
        pool_path = root / "pool.json"
        trace_path = root / "trace.jsonl"
        result_path = root / "result.json"
        with contextlib.redirect_stdout(io.StringIO()):
            result = run_cegar.run(
                upper=1,
                add_per_iteration=4,
                time_limit_s=10,
                workers=1,
                random_seed=1,
                symmetry="none",
                max_iterations=0,
                pool_path=pool_path,
                result_path=result_path,
                trace_path=trace_path,
            )
        if result["status"] != "UNSAT_CANDIDATE":
            raise AssertionError("K=1 runner smoke did not close")
        if result["iterations"] != 2 or result["pool_size"] != 4:
            raise AssertionError("K=1 runner smoke changed")
        pool_bytes = pool_path.read_bytes()
        if result["pool_sha256"] != hashlib.sha256(pool_bytes).hexdigest():
            raise AssertionError("result does not bind the pool bytes")
        if (
            result["trace_sha256"]
            != hashlib.sha256(trace_path.read_bytes()).hexdigest()
        ):
            raise AssertionError("result does not bind the trace bytes")
        triples = run_cegar.load_pool(pool_path, 1, "none")
        if len(triples) != 4:
            raise AssertionError("saved K=1 pool did not replay")
        try:
            run_cegar.run(
                upper=1,
                add_per_iteration=4,
                time_limit_s=10,
                workers=1,
                random_seed=1,
                symmetry="none",
                max_iterations=0,
                pool_path=pool_path,
                result_path=root / "stale-trace-result.json",
                trace_path=trace_path,
            )
        except ValueError:
            pass
        else:
            raise AssertionError("existing session trace was accepted")

        resumed_path = root / "resumed.json"
        with contextlib.redirect_stdout(io.StringIO()):
            resumed = run_cegar.run(
                upper=1,
                add_per_iteration=4,
                time_limit_s=10,
                workers=1,
                random_seed=1,
                symmetry="none",
                max_iterations=0,
                pool_path=pool_path,
                result_path=resumed_path,
                trace_path=None,
            )
        if (
            resumed["status"] != "UNSAT_CANDIDATE"
            or resumed["iterations"] != 1
            or resumed["pool_sha256"] != result["pool_sha256"]
        ):
            raise AssertionError("K=1 resumed terminal result changed")

        duplicate_path = root / "duplicate.json"
        duplicate = run_cegar.pool_document(triples, 1, "none")
        duplicate["triples"].append(duplicate["triples"][0])
        duplicate_path.write_text(json.dumps(duplicate))
        try:
            run_cegar.load_pool(duplicate_path, 1, "none")
        except ValueError:
            pass
        else:
            raise AssertionError("duplicate pool triple was accepted")

        wrong_box_path = root / "wrong-box.json"
        wrong_box = run_cegar.pool_document(triples, 1, "none")
        wrong_box["upper"] = 2
        wrong_box_path.write_text(json.dumps(wrong_box))
        try:
            run_cegar.load_pool(wrong_box_path, 1, "none")
        except ValueError:
            pass
        else:
            raise AssertionError("pool from a different box was accepted")

        extra_field_path = root / "extra-field.json"
        extra_field = run_cegar.pool_document(triples, 1, "none")
        extra_field["note"] = "not part of the schema"
        extra_field_path.write_text(json.dumps(extra_field))
        try:
            run_cegar.load_pool(extra_field_path, 1, "none")
        except ValueError:
            pass
        else:
            raise AssertionError("extra pool field was accepted")

        try:
            run_cegar.run(
                upper=1,
                add_per_iteration=4,
                time_limit_s=10,
                workers=1,
                random_seed=1,
                symmetry="none",
                max_iterations=0,
                pool_path=pool_path,
                result_path=pool_path,
                trace_path=None,
            )
        except ValueError:
            pass
        else:
            raise AssertionError("aliased pool and result paths were accepted")
    return 7


def test_evaluator_cli() -> int:
    with tempfile.TemporaryDirectory(prefix="parkability-evaluate-") as directory:
        output = Path(directory) / "landscape.json"
        details = Path(directory) / "bases.jsonl"
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "tracks" / "parkability" / "evaluate.py"),
                str(ROOT / "results" / "tb4.json"),
                "--output",
                str(output),
                "--details",
                str(details),
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        result = json.loads(output.read_text())
        detail_bytes = details.read_bytes()
        if result["details"]["records"] != 167:
            raise AssertionError("evaluator detail record count changed")
        if result["details"]["sha256"] != hashlib.sha256(detail_bytes).hexdigest():
            raise AssertionError("evaluator output does not bind details")
        if detail_bytes.count(b"\n") != result["efx0_base_count"]:
            raise AssertionError("evaluator details are incomplete")
    return 3


def main() -> None:
    test_literal_zero_semantics()
    cases, triples = test_small_differential()
    test_basin1_regression()
    master_cases = test_master_cuts()
    lra_cases = test_lra_master()
    fast_cases = test_fast_count()
    small_static, target_static = test_one_nonsingleton_certificates()
    source_census_cases = test_source_census()
    normal_form_matrices, normal_form_allocations = (
        test_threshold_cycle_normal_form()
    )
    favorite_pair_cases = test_favorite_pair_construction()
    complementary_wall_cases = test_complementary_wall()
    partition_count, partition_encoding_cases = test_partition_reduction()
    complete_efx_pool_cases = test_complete_efx_lra_pool()
    double_lex_cases, orbit_cases = test_double_lex()
    runner_cases = test_pool_and_runner()
    evaluator_cases = test_evaluator_cli()
    print(
        f"PASS parkability differential: {cases} small matrices, "
        f"{triples} small triples, basin-1 exact regression, "
        f"{master_cases} master cases, {double_lex_cases} DoubleLex encodings, "
        f"{lra_cases} LRA cases, "
        f"{fast_cases} vectorized counts, "
        f"{small_static}+{target_static} static shape certificates, "
        f"{source_census_cases} source-census obstruction, "
        f"{normal_form_allocations} threshold-normal forms on "
        f"{normal_form_matrices} matrices, "
        f"{favorite_pair_cases} favorite-pair constructions, "
        f"{complementary_wall_cases} complementary-wall points, "
        f"{partition_count} unlabeled partitions, "
        f"{partition_encoding_cases} partition encodings, "
        f"{complete_efx_pool_cases} direct-EFX pool records, "
        f"{orbit_cases} DoubleLex orbits, {runner_cases} runner cases, "
        f"{evaluator_cases} evaluator cases"
    )


if __name__ == "__main__":
    main()
