#!/usr/bin/env python3
"""cvc5 proofs, checked by Ethos, for the 2961 five-player systems of Appendix A.2.

For each configuration (same enumeration and order as batch3.py) this script
  1. builds the system (E1)-(E6) of closecfg3.Prog3 at target 1/2 without
     anchors (exactly the system batch3.py decides with --no-anchors) and
     writes it as an SMT-LIB 2 file (logic QF_LRA) with z3's printer;
  2. decides that file with the z3 executable and with cvc5 (fresh processes);
  3. asks cvc5 for a proof in the CPC format (--produce-proofs
     --proof-pedantic=1 --no-proof-allow-trust, as for the six-player proofs);
  4. checks the proof with Ethos against the CPC signatures, with the formula
     file given as the Ethos `reference`, so that every assumption of the proof
     must be an assertion of the formula;
  5. checks that the last proof step concludes `false` and that the proof
     contains no `trust` step (Ethos accepts a proof that stops early).

One change to the printed formula: z3 prints a sum of one term as `(+ t)`,
which cvc5 rejects under --strict-parsing.  The script therefore replaces
z3.Sum by a version that returns the single term itself; the system is
otherwise built by closecfg3 unchanged.

Formulas and proofs are written to a temporary directory and deleted after
hashing, except for the configurations listed in KEEP (kept, gzip-compressed,
in output/s5_cpc_sample/).  The result is output/s5_cpc.json: per configuration
the SHA-256 of the formula and of the proof, proof size, and every verdict.

Solvers: environment variables Z3, CVC5, ETHOS, CPC_SIGNATURES as for
verifiers/s6/replay_frozen_formulas.py.

usage: python3 prove_s5_cpc.py [--jobs 8] [--limit K]
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "lib"))

import z3  # noqa: E402

_SUM = z3.Sum


def _sum(args):
    args = list(args)
    return args[0] if len(args) == 1 else _SUM(args)


z3.Sum = _sum  # closecfg3 calls z3.Sum through the module, so this reaches it

import arith22  # noqa: E402
import closecfg3  # noqa: E402

CVC5 = os.environ.get("CVC5") or shutil.which("cvc5") or "cvc5"
ETHOS = os.environ.get("ETHOS") or shutil.which("ethos") or "ethos"
SIGS = Path(os.environ.get("CPC_SIGNATURES", "cpc"))
Z3 = os.environ.get("Z3") or shutil.which("z3") or "z3"
ROOT = HERE.parents[1]
OUT = ROOT / "output" / "s5_cpc.json"
SAMPLE = ROOT / "output" / "s5_cpc_sample"
TARGET = F(1, 2)
# Kept in full: the extremal configuration of Proposition 19(a) and every 250th.
EXTREMAL = ((3, 2), (1, 4), [[1, 2], [0, 2]])


def configurations():
    out = []
    for r in arith22.compositions(5):
        for c in arith22.compositions(5):
            for tbl in arith22.tables(r, c):
                out.append((r, c, tbl))
    return out


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run(cmd, timeout):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out, code = p.stdout, p.returncode
        err = p.stderr
    except subprocess.TimeoutExpired:
        out, code, err = "", -1, "TIMEOUT"
    return out, err, code, round(time.time() - t0, 2)


def first(text):
    lines = text.strip().splitlines()
    return lines[0].strip() if lines else ""


def one(job):
    idx, (r, c, tbl), keep = job
    row = {"index": idx, "lmin": list(r), "lmax": list(c), "tbl": tbl}
    prog = closecfg3.Prog3(r, c, tbl, TARGET, anchors=False)
    formula = "(set-logic QF_LRA)\n" + prog.s.to_smt2()
    fbytes = formula.encode()
    row["formula_sha256"] = sha(fbytes)
    row["formula_bytes"] = len(fbytes)
    with tempfile.TemporaryDirectory(prefix="s5cpc-") as tmp:
        tmp = Path(tmp)
        fpath = tmp / "f.smt2"
        fpath.write_bytes(fbytes)
        out, err, code, sec = run([Z3, str(fpath)], 600)
        row["z3"] = {"first_line": first(out + err), "exit_code": code, "seconds": sec}
        out, err, code, sec = run(
            [CVC5, "--strict-parsing", "--produce-proofs", "--proof-pedantic=1",
             "--no-proof-allow-trust", "--dump-proofs", "--tlimit=600000", str(fpath)], 660)
        row["cvc5"] = {"first_line": first(out + err), "exit_code": code, "seconds": sec}
        lines = out.splitlines()
        # cvc5 prints "unsat", then the proof wrapped in one pair of parentheses.
        ok_shape = len(lines) >= 4 and lines[0] == "unsat" and lines[1] == "(" and lines[-1] == ")"
        proof = "\n".join(lines[2:-1]) + "\n" if ok_shape else ""
        pbytes = proof.encode()
        row["proof_sha256"] = sha(pbytes)
        row["proof_bytes"] = len(pbytes)
        body = [ln for ln in proof.splitlines() if not ln.startswith("(declare-const ")]
        row["last_step_concludes_false"] = bool(body) and body[-1].startswith("(step ") and \
            body[-1].split()[2:3] == ["false"]
        row["trust_steps"] = sum(1 for ln in body if ":rule trust" in ln)
        row["assume_steps"] = sum(1 for ln in body if ln.startswith("(assume "))
        # Declarations come from the reference formula, so the proof's own
        # declare-const lines are dropped from the Ethos input.
        wrapper = tmp / "proof-with-signatures.eo"
        wrapper.write_text(
            f'(include "{SIGS / "Cpc.eo"}")\n'
            f'(include "{SIGS / "expert" / "CpcExpert.eo"}")\n'
            f'(reference "{fpath}")\n' + "\n".join(body) + "\n")
        out, err, code, sec = run([ETHOS, str(wrapper)], 900)
        row["ethos"] = {"first_line": first(out + err), "exit_code": code, "seconds": sec}
        if keep:
            SAMPLE.mkdir(parents=True, exist_ok=True)
            stem = f"cfg{idx:04d}"
            with gzip.GzipFile(SAMPLE / f"{stem}.smt2.gz", "wb", mtime=0) as g:
                g.write(fbytes)
            with gzip.GzipFile(SAMPLE / f"{stem}.cpc.gz", "wb", mtime=0) as g:
                g.write(pbytes)
    row["pass"] = (row["z3"]["first_line"] == "unsat" and row["cvc5"]["first_line"] == "unsat"
                   and row["ethos"]["first_line"] == "correct" and row["ethos"]["exit_code"] == 0
                   and row["last_step_concludes_false"] and row["trust_steps"] == 0
                   and row["assume_steps"] > 0)
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--limit", type=int, default=None, help="first K configurations only (testing)")
    a = ap.parse_args()
    cfgs = configurations()
    total = len(cfgs)
    if a.limit:
        cfgs = cfgs[: a.limit]
    jobs = [(i, cfg, i % 250 == 0 or (tuple(cfg[0]), tuple(cfg[1]), cfg[2]) == EXTREMAL)
            for i, cfg in enumerate(cfgs)]
    t0 = time.time()
    rows = []
    with Pool(a.jobs) as pool:
        for row in pool.imap_unordered(one, jobs, chunksize=1):
            rows.append(row)
            if len(rows) % 100 == 0 or len(rows) == len(jobs):
                print(f"{len(rows)}/{len(jobs)} pass={sum(r['pass'] for r in rows)} "
                      f"proof_MB={sum(r['proof_bytes'] for r in rows) / 1e6:.0f} "
                      f"({round(time.time() - t0)} s)", flush=True)
    rows.sort(key=lambda r: r["index"])
    status = "PASS" if len(rows) == total == 2961 and all(r["pass"] for r in rows) else "FAIL"
    payload = {
        "status": status,
        "configurations_enumerated": total,
        "configurations_checked": len(rows),
        "passed": sum(r["pass"] for r in rows),
        "target": str(TARGET),
        "anchors": False,
        "total_proof_bytes": sum(r["proof_bytes"] for r in rows),
        "total_formula_bytes": sum(r["formula_bytes"] for r in rows),
        "wall_seconds": round(time.time() - t0),
        "z3_version": first(run([Z3, "--version"], 60)[0]),
        "cvc5_version": first(run([CVC5, "--version"], 60)[0]),
        "cvc5_binary_sha256": sha(Path(CVC5).read_bytes()),
        "ethos_binary_sha256": sha(Path(ETHOS).read_bytes()),
        "cpc_signature_sha256": {f: sha((SIGS / f).read_bytes())
                                 for f in ("Cpc.eo", "expert/CpcExpert.eo")},
        "sample_kept": sorted(f"cfg{j[0]:04d}" for j in jobs if j[2]),
        "rows": rows,
    }
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps(payload, indent=1) + "\n")
    print("STATUS", status)
    sys.exit(0 if status == "PASS" else 1)


if __name__ == "__main__":
    main()
