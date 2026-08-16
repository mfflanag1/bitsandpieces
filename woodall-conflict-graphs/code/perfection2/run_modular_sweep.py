#!/usr/bin/env python3
"""Replayable, fail-closed driver for the modular P_m partition sweep.

Run one or more deterministic shards::

    python run_modular_sweep.py run --m 9 --shard-count 8 \
        --shard-index 0 --output p9-shard-0.jsonl

Then aggregate only after every shard is present::

    python run_modular_sweep.py aggregate p9-shard-*.jsonl \
        --output p9-summary.json

Every shard records its exact parameters, source hashes, Python/PySAT versions,
the digest of the complete ordered quotient, and one durable JSON record per
partition.  Aggregation re-enumerates the quotient and refuses an INFEASIBLE
verdict on missing, duplicated, mismatched, budgeted, or malformed records.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
import os
import platform
import sys
import time
from pathlib import Path

import pm_sat
from pm_enum import Config


SCHEMA = "P_m-modular-sweep-v1"
HERE = Path(__file__).resolve().parent
SOURCE_FILES = (HERE / "pm_sat.py", HERE / "pm_enum.py", Path(__file__).resolve())


def require(condition, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def source_hashes() -> dict[str, str]:
    return {path.name: sha256_file(path) for path in SOURCE_FILES}


def part_key(blocks) -> tuple[int, ...]:
    return tuple(sorted(int(block) for block in blocks))


def quotient(m: int):
    parts = pm_sat.dedup_partitions(m)
    rows = [
        {
            "blocks": part_key(blocks),
            "canonical": tuple(pm_sat.canon_partition(m, blocks)),
        }
        for blocks in parts
    ]
    digest = hashlib.sha256()
    for index, row in enumerate(rows):
        digest.update(
            json.dumps(
                [index, row["blocks"], row["canonical"]],
                separators=(",", ":"),
            ).encode("ascii")
        )
        digest.update(b"\n")
    return parts, rows, digest.hexdigest()


def package_version(name: str) -> str:
    try:
        return importlib.metadata.version(name)
    except importlib.metadata.PackageNotFoundError:
        return "NOT INSTALLED"


def header(args, partition_count: int, partition_digest: str) -> dict:
    return {
        "record": "header",
        "schema": SCHEMA,
        "m": args.m,
        "gen_order": "mod",
        "solver": args.solver,
        "shard_index": args.shard_index,
        "shard_count": args.shard_count,
        "partition_count": partition_count,
        "partition_digest": partition_digest,
        "source_sha256": source_hashes(),
        "python": sys.version,
        "platform": platform.platform(),
        "python_sat": package_version("python-sat"),
    }


def read_jsonl(path: Path) -> list[dict]:
    records = []
    with path.open() as handle:
        for line_number, line in enumerate(handle, 1):
            try:
                record = json.loads(line)
            except json.JSONDecodeError as error:
                raise AssertionError(
                    f"{path}:{line_number}: malformed JSON: {error}"
                ) from error
            require(isinstance(record, dict), f"{path}:{line_number}: non-object record")
            records.append(record)
    return records


def durable_append(path: Path, record: dict) -> None:
    rendered = json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n"
    with path.open("a") as handle:
        handle.write(rendered)
        handle.flush()
        os.fsync(handle.fileno())


def stable_header_fields(record: dict) -> dict:
    return {
        key: value
        for key, value in record.items()
        if key not in {"shard_index", "platform"}
    }


def validate_header(actual: dict, expected: dict, path: Path) -> None:
    require(
        actual.get("record") == "header",
        f"{path}: first record is not a header",
    )
    require(actual == expected, f"{path}: header does not match this invocation")


def json_safe(value):
    if isinstance(value, dict):
        return {str(key): json_safe(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [json_safe(item) for item in value]
    if isinstance(value, set):
        return sorted(json_safe(item) for item in value)
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    return repr(value)


def run(args) -> int:
    require(args.m >= 3, "m must be at least 3")
    require(
        0 <= args.shard_index < args.shard_count,
        "shard index must lie in [0, shard count)",
    )
    require(args.max_partitions >= 0, "max partitions must be nonnegative")
    require(args.max_models > 0, "max models must be positive")
    require(
        args.time_budget is None or args.time_budget > 0,
        "time budget must be positive",
    )
    output = args.output.resolve()
    parts, quotient_rows, partition_digest = quotient(args.m)
    expected_header = header(args, len(parts), partition_digest)

    terminal = {}
    if output.exists():
        require(args.resume, f"{output} exists; pass --resume to continue it")
        records = read_jsonl(output)
        require(records, f"{output} is empty")
        validate_header(records[0], expected_header, output)
        for record in records[1:]:
            if record.get("record") != "result":
                continue
            index = record.get("partition_index")
            require(
                isinstance(index, int) and 0 <= index < len(parts),
                f"{output}: invalid partition index {index!r}",
            )
            require(
                index % args.shard_count == args.shard_index,
                f"{output}: partition {index} belongs to a different shard",
            )
            require(
                record.get("blocks") == list(quotient_rows[index]["blocks"]),
                f"{output}: partition {index} block record mismatch",
            )
            require(
                record.get("canonical")
                == list(quotient_rows[index]["canonical"]),
                f"{output}: partition {index} canonical record mismatch",
            )
            if record.get("status") in {"INFEASIBLE", "FEASIBLE"}:
                require(
                    index not in terminal,
                    f"{output}: duplicate terminal result {index}",
                )
                terminal[index] = record
    else:
        require(not args.resume, f"{output} does not exist; omit --resume")
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("x") as handle:
            handle.write(
                json.dumps(expected_header, sort_keys=True, separators=(",", ":"))
                + "\n"
            )
            handle.flush()
            os.fsync(handle.fileno())

    prior_feasible = [
        record for record in terminal.values() if record["status"] == "FEASIBLE"
    ]
    if prior_feasible:
        for record in prior_feasible:
            exact_replay_feasible(args.m, record)
        print("FEASIBLE terminal result already present and exactly replayed")
        return 0

    assigned = [
        index for index in range(len(parts))
        if index % args.shard_count == args.shard_index
    ]
    pending = [index for index in assigned if index not in terminal]
    if args.max_partitions:
        pending = pending[: args.max_partitions]

    started = time.time()
    newly_completed = 0
    for index in pending:
        build_started = time.time()
        instance = pm_sat.PmInstance(
            args.m,
            parts[index],
            solver_name=args.solver,
            gen_order="mod",
        )
        static_clauses = len(instance.clauses)
        variables = instance.pool.top
        build_seconds = time.time() - build_started
        solve_started = time.time()
        status, info = instance.solve(
            max_models=args.max_models,
            time_budget=args.time_budget,
        )
        solve_seconds = time.time() - solve_started
        record = {
            "record": "result",
            "partition_index": index,
            "blocks": list(quotient_rows[index]["blocks"]),
            "canonical": list(quotient_rows[index]["canonical"]),
            "status": status,
            "static_clauses": static_clauses,
            "final_clauses": len(instance.clauses),
            "variables_after_build": variables,
            "variables_final": instance.pool.top,
            "build_seconds": build_seconds,
            "solve_seconds": solve_seconds,
            "time_budget": args.time_budget,
            "max_models": args.max_models,
        }
        if status == "FEASIBLE":
            arcs, check, models = info
            verified, verified_info = Config(args.m, arcs).full_check(want_witness=True)
            require(
                verified,
                f"partition {index}: solver witness failed exact replay",
            )
            record.update(
                {
                    "models": models,
                    "arcs": [list(arc) for arc in arcs],
                    "checker": json_safe(check),
                    "checker_replay": json_safe(verified_info),
                }
            )
        else:
            require(
                status in {"INFEASIBLE", "BUDGET"},
                f"partition {index}: unexpected solver status {status!r}",
            )
            record.update({"models": info["models"], "learned": info["learned"]})
        durable_append(output, record)
        newly_completed += status in {"INFEASIBLE", "FEASIBLE"}
        print(
            f"[{index + 1}/{len(parts)}] {status} "
            f"build={build_seconds:.3f}s solve={solve_seconds:.3f}s",
            flush=True,
        )
        if status == "FEASIBLE":
            return 0
        if status == "BUDGET":
            print("BUDGET is not a verdict; resume after increasing the limit", file=sys.stderr)
            return 2

    remaining = len(assigned) - len(terminal) - newly_completed
    summary = {
        "record": "shard-summary",
        "completed_terminal_results": len(terminal) + newly_completed,
        "assigned_partitions": len(assigned),
        "remaining_partitions": remaining,
        "elapsed_seconds_this_invocation": time.time() - started,
    }
    durable_append(output, summary)
    print(json.dumps(summary, sort_keys=True), flush=True)
    return 0 if remaining == 0 else 2


def exact_replay_feasible(m: int, record: dict) -> None:
    arcs = [tuple(arc) for arc in record["arcs"]]
    ok, _info = Config(m, arcs).full_check(want_witness=True)
    require(
        ok,
        f"partition {record['partition_index']}: stored feasible witness failed",
    )


def aggregate(args) -> int:
    paths = [path.resolve() for path in args.inputs]
    require(paths, "no shard files supplied")
    parsed = [(path, read_jsonl(path)) for path in paths]
    for path, records in parsed:
        require(records, f"{path}: empty")
        require(records[0].get("record") == "header", f"{path}: missing header")
    headers = [records[0] for _path, records in parsed]
    common = stable_header_fields(headers[0])
    require(
        all(stable_header_fields(item) == common for item in headers[1:]),
        "shard headers disagree",
    )
    require(common["schema"] == SCHEMA, "unknown shard schema")
    require(common["gen_order"] == "mod", "shard is not a modular-family run")
    require(
        common["source_sha256"] == source_hashes(),
        "current source hashes differ from the recorded run",
    )
    m = common["m"]
    parts, quotient_rows, digest = quotient(m)
    require(
        len(parts) == common["partition_count"],
        "partition count differs from the recorded run",
    )
    require(digest == common["partition_digest"], "partition digest mismatch")

    shard_count = common["shard_count"]
    shard_indices = [header["shard_index"] for header in headers]
    require(
        len(set(shard_indices)) == len(shard_indices),
        "duplicate shard file",
    )
    require(
        all(0 <= index < shard_count for index in shard_indices),
        "invalid shard index",
    )
    terminal = {}
    budgets = []
    for (path, records), header in zip(parsed, headers):
        shard_index = header["shard_index"]
        for record in records[1:]:
            if record.get("record") != "result":
                continue
            index = record.get("partition_index")
            require(
                isinstance(index, int) and 0 <= index < len(parts),
                f"{path}: invalid partition index {index!r}",
            )
            require(
                index % shard_count == shard_index,
                f"{path}: partition {index} belongs to a different shard",
            )
            require(
                record.get("blocks") == list(quotient_rows[index]["blocks"]),
                f"{path}: partition {index} block record mismatch",
            )
            require(
                record.get("canonical")
                == list(quotient_rows[index]["canonical"]),
                f"{path}: partition {index} canonical record mismatch",
            )
            status = record.get("status")
            if status == "BUDGET":
                budgets.append(index)
            elif status in {"INFEASIBLE", "FEASIBLE"}:
                require(
                    index not in terminal,
                    f"duplicate terminal result at {index}",
                )
                terminal[index] = record
            else:
                raise AssertionError(f"{path}: invalid result status {status!r}")

    feasible = sorted(index for index, record in terminal.items()
                      if record["status"] == "FEASIBLE")
    for index in feasible:
        exact_replay_feasible(m, terminal[index])
    missing_shards = sorted(set(range(shard_count)) - set(shard_indices))
    missing_partitions = sorted(set(range(len(parts))) - set(terminal))
    unresolved_budgets = sorted(set(budgets) - set(terminal))
    if feasible:
        verdict = "FEASIBLE"
    elif not missing_shards and not missing_partitions and not unresolved_budgets:
        require(
            all(record["status"] == "INFEASIBLE" for record in terminal.values()),
            "complete negative sweep contains a non-INFEASIBLE result",
        )
        verdict = "INFEASIBLE"
    else:
        verdict = "INCOMPLETE"
    summary = {
        "schema": SCHEMA,
        "m": m,
        "verdict": verdict,
        "gen_order": "mod",
        "solver": common["solver"],
        "partition_count": len(parts),
        "partition_digest": digest,
        "terminal_results": len(terminal),
        "feasible_partition_indices": feasible,
        "unresolved_budget_records": unresolved_budgets,
        "missing_shards": missing_shards,
        "missing_partition_count": len(missing_partitions),
        "missing_partition_indices": missing_partitions,
        "source_sha256": common["source_sha256"],
    }
    rendered = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    if args.output:
        output = args.output.resolve()
        output.parent.mkdir(parents=True, exist_ok=True)
        temporary = output.with_name(output.name + ".tmp")
        temporary.write_text(rendered)
        os.replace(temporary, output)
    print(rendered, end="")
    return 0 if verdict in {"FEASIBLE", "INFEASIBLE"} else 2


def parse_args():
    parser = argparse.ArgumentParser()
    subparsers = parser.add_subparsers(dest="command", required=True)

    runner = subparsers.add_parser("run")
    runner.add_argument("--m", type=int, required=True)
    runner.add_argument("--solver", choices=("g3", "cd"), default="g3")
    runner.add_argument("--shard-index", type=int, default=0)
    runner.add_argument("--shard-count", type=int, default=1)
    runner.add_argument("--output", type=Path, required=True)
    runner.add_argument("--resume", action="store_true")
    runner.add_argument("--time-budget", type=float)
    runner.add_argument("--max-models", type=int, default=2_000_000)
    runner.add_argument(
        "--max-partitions",
        type=int,
        default=0,
        help="pilot only: stop after this many new partitions (aggregate stays incomplete)",
    )

    aggregator = subparsers.add_parser("aggregate")
    aggregator.add_argument("inputs", type=Path, nargs="+")
    aggregator.add_argument("--output", type=Path)
    return parser.parse_args()


if __name__ == "__main__":
    arguments = parse_args()
    try:
        code = run(arguments) if arguments.command == "run" else aggregate(arguments)
    except (AssertionError, OSError, ValueError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        code = 2
    raise SystemExit(code)
