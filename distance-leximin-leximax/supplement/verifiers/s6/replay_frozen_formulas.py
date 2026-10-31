#!/usr/bin/env python3
"""Replay of the fifteen frozen six-player formulas of Appendix A.1.

For each frozen formula certificates/strict_exchange_<case>.smt2 this script
  1. records the SHA256 of the formula and of the stored CPC proof,
  2. decides the formula with Z3 and with cvc5 (fresh processes),
  3. re-checks the STORED CPC proof with Ethos (the proof is not regenerated).
Solvers are found through the environment variables Z3, CVC5, ETHOS and
CPC_SIGNATURES (the directory proofs/eo/cpc of the cvc5 1.3.3 source tree).
The result is written to output/s6_replay.json at the package root.
"""
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import os
import shutil

HERE = Path(__file__).resolve().parent
CERT = HERE / "certificates"
CVC5 = Path(os.environ.get("CVC5") or shutil.which("cvc5") or "cvc5")
ETHOS = Path(os.environ.get("ETHOS") or shutil.which("ethos") or "ethos")
SIGS = Path(os.environ.get("CPC_SIGNATURES", "cpc"))
Z3 = os.environ.get("Z3", "z3")
OUT = HERE.parents[1] / "output" / "s6_replay.json"
OUT.parent.mkdir(exist_ok=True)

CASES = [
    f"p{p}_n{m}_t{6 - p - m}" for p in range(1, 6) for m in range(1, 7 - p)
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd, timeout):
    start = time.time()
    try:
        done = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = (done.stdout + done.stderr).strip()
        code = done.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -1
    first = out.splitlines()[0].strip() if out else ""
    return {"first_line": first, "exit_code": code, "seconds": round(time.time() - start, 2)}


def main():
    rows = []
    for case in CASES:
        formula = CERT / f"strict_exchange_{case}.smt2"
        proof = CERT / f"strict_exchange_{case}.cpc"
        record = json.loads((CERT / f"strict_exchange_{case}.json").read_text())
        row = {
            "case": case,
            "formula_sha256": sha(formula),
            "formula_sha256_matches_record": sha(formula) == record.get("formula_sha256"),
            "stored_proof_sha256": sha(proof),
            "stored_proof_sha256_matches_record": sha(proof) == record["cpc_proof"].get("proof_sha256"),
            "z3": run([Z3, str(formula)], 900),
            "cvc5": run([str(CVC5), "--strict-parsing", "--tlimit=900000", str(formula)], 960),
        }
        with tempfile.TemporaryDirectory(prefix="s6-ethos-") as tmp:
            wrapper = Path(tmp) / "proof-with-signatures.cpc"
            wrapper.write_text(
                f'(include "{SIGS / "Cpc.eo"}")\n'
                f'(include "{SIGS / "expert" / "CpcExpert.eo"}")\n'
                + proof.read_text()
            )
            row["ethos_on_stored_proof"] = run([str(ETHOS), str(wrapper)], 960)
        rows.append(row)
        print(json.dumps(row), flush=True)
    ok = all(
        r["z3"]["first_line"] == "unsat"
        and r["cvc5"]["first_line"] == "unsat"
        and r["ethos_on_stored_proof"]["first_line"] == "correct"
        and r["formula_sha256_matches_record"]
        and r["stored_proof_sha256_matches_record"]
        for r in rows
    )
    payload = {
        "status": "PASS" if ok and len(rows) == 15 else "FAIL",
        "z3_version": subprocess.run([Z3, "--version"], capture_output=True, text=True).stdout.strip(),
        "cvc5_version": subprocess.run([str(CVC5), "--version"], capture_output=True, text=True).stdout.splitlines()[0],
        "cvc5_binary_sha256": sha(CVC5),
        "ethos_binary_sha256": sha(ETHOS),
        "rows": rows,
    }
    OUT.write_text(json.dumps(payload, indent=2) + "\n")
    print("STATUS", payload["status"])
    sys.exit(0 if payload["status"] == "PASS" else 1)


if __name__ == "__main__":
    main()
