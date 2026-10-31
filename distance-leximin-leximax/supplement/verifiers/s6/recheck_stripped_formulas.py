#!/usr/bin/env python3
"""Strict re-check of the fifteen frozen six-player formulas of Appendix A.1.

Ethos cannot take the frozen formulas as a `reference` because they carry
`:named` attributes.  For each case this script
  1. writes a copy of certificates/strict_exchange_<case>.smt2 with every
     `(assert (! F :named aK))` replaced by `(assert F)` (same assertions, same
     order, same declarations) and every standalone integer numeral N by the
     decimal N.0 (in QF_LRA both denote the same real; Ethos type-checks the
     reference strictly and rejects an Int literal in a Real position, which
     was the parse failure of the first run) to output/s6_stripped_formulas/;
  2. checks with the z3 Python parser that the copy's assertions are, term for
     term, the frozen file's assertions (z3 reads `1` in a Real position as
     the real 1, and ignores names), then decides the stripped copy with Z3 and with cvc5 --strict-parsing;
  3. checks the STORED CPC proof with Ethos, the stripped copy given as the
     `reference` (so every `assume` of the proof must be an assertion of the
     formula); the proof's own declare-const lines are dropped, as in
     verifiers/s5close/prove_s5_cpc.py;
  4. checks that the last proof step concludes `false` and that the proof has
     no `trust` step (Ethos accepts a proof that stops early).
Ethos outcomes are classified as `correct` (exit 0, first line "correct"),
`rejected` (non-zero exit with the message "was not part of the referenced
assertions") or `error` (anything else, e.g. a parse or type error); only
`correct` passes, and an `error` never counts as a rejection.
Two controls on case p1_n1_t4: (a) the reference with one assertion deleted
must make Ethos reject the stored proof for that reason; (b) the proof with
its last step deleted must fail check 4.
Solvers: environment variables Z3, CVC5, ETHOS, CPC_SIGNATURES as for
replay_frozen_formulas.py.  Result: output/s6_strict_recheck.json.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE / "certificates"
ROOT = HERE.parents[1]
STRIPPED = ROOT / "output" / "s6_stripped_formulas"
OUT = ROOT / "output" / "s6_strict_recheck.json"
CVC5 = os.environ.get("CVC5") or shutil.which("cvc5") or "cvc5"
ETHOS = os.environ.get("ETHOS") or shutil.which("ethos") or "ethos"
SIGS = Path(os.environ.get("CPC_SIGNATURES", "cpc"))
Z3 = os.environ.get("Z3") or shutil.which("z3") or "z3"

CASES = [f"p{p}_n{m}_t{6 - p - m}" for p in range(1, 6) for m in range(1, 7 - p)]
NAMED = re.compile(r"^\(assert \(! (.*) :named a(\d+)\)\)$")
NUMERAL = re.compile(r"(?<=[\s(])([0-9]+)(?=[\s)])")
REJECT = "was not part of the referenced assertions"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(cmd, timeout):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out, code = (p.stdout + p.stderr).strip(), p.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -1
    first = out.splitlines()[0].strip() if out else ""
    return {"first_line": first, "exit_code": code, "seconds": round(time.time() - t0, 2),
            "output_tail": out[-400:]}


def strip(text):
    lines, k = [], 0
    for ln in text.splitlines():
        if ln.startswith("(assert"):
            m = NAMED.match(ln)
            if not m or int(m.group(2)) != k:
                raise SystemExit(f"unexpected assert line: {ln[:80]}")
            ln, k = "(assert " + NUMERAL.sub(r"\1.0", m.group(1)) + ")", k + 1
        lines.append(ln)
    return "\n".join(lines) + "\n", k


def ethos(proof_body, reference, tmp):
    wrapper = Path(tmp) / "proof-with-signatures.eo"
    wrapper.write_text(
        f'(include "{SIGS / "Cpc.eo"}")\n'
        f'(include "{SIGS / "expert" / "CpcExpert.eo"}")\n'
        f'(reference "{reference}")\n' + "\n".join(proof_body) + "\n")
    r = run([ETHOS, str(wrapper)], 960)
    if r["exit_code"] == 0 and r["first_line"] == "correct":
        r["outcome"] = "correct"
    elif r["exit_code"] != 0 and REJECT in r["output_tail"]:
        r["outcome"] = "rejected"
    else:
        r["outcome"] = "error"
    return r


def same_terms(a, b):
    import z3
    x, y = z3.parse_smt2_file(str(a)), z3.parse_smt2_file(str(b))
    return len(x) == len(y) > 0 and all(u.eq(v) for u, v in zip(x, y))


def shape(body):
    last = body[-1] if body else ""
    return {
        "last_step_concludes_false": last.startswith("(step ") and last.split()[2:3] == ["false"],
        "trust_steps": sum(1 for ln in body if ":rule trust" in ln),
        "assume_steps": sum(1 for ln in body if ln.startswith("(assume ")),
    }


def main():
    STRIPPED.mkdir(parents=True, exist_ok=True)
    rows = []
    for case in CASES:
        src = CERT / f"strict_exchange_{case}.smt2"
        proof = CERT / f"strict_exchange_{case}.cpc"
        text, n_assert = strip(src.read_text())
        dst = STRIPPED / f"strict_exchange_{case}.smt2"
        dst.write_text(text)
        body = [ln for ln in proof.read_text().splitlines() if not ln.startswith("(declare-const ")]
        row = {
            "case": case,
            "frozen_formula_sha256": sha(src.read_bytes()),
            "stripped_formula_sha256": sha(dst.read_bytes()),
            "assertions": n_assert,
            "stored_proof_sha256": sha(proof.read_bytes()),
            "same_assertions_as_frozen": same_terms(src, dst),
            "z3": run([Z3, str(dst)], 900),
            "cvc5": run([CVC5, "--strict-parsing", "--tlimit=900000", str(dst)], 960),
            **shape(body),
        }
        with tempfile.TemporaryDirectory(prefix="s6-strict-") as tmp:
            row["ethos_with_reference"] = ethos(body, dst, tmp)
        row["pass"] = (row["same_assertions_as_frozen"] and row["z3"]["first_line"] == "unsat" and row["cvc5"]["first_line"] == "unsat"
                       and row["ethos_with_reference"]["outcome"] == "correct"
                       and row["last_step_concludes_false"] and row["trust_steps"] == 0
                       and row["assume_steps"] > 0)
        rows.append(row)
        print(json.dumps(row), flush=True)

    # Controls on the first case.
    case = CASES[0]
    dst = STRIPPED / f"strict_exchange_{case}.smt2"
    body = [ln for ln in (CERT / f"strict_exchange_{case}.cpc").read_text().splitlines()
            if not ln.startswith("(declare-const ")]
    with tempfile.TemporaryDirectory(prefix="s6-ctl-") as tmp:
        lines = dst.read_text().splitlines()
        i = next(j for j, ln in enumerate(lines) if ln.startswith("(assert"))
        bad_ref = Path(tmp) / "missing_first_assert.smt2"
        bad_ref.write_text("\n".join(lines[:i] + lines[i + 1:]) + "\n")
        ctl_a = ethos(body, bad_ref, tmp)
    ctl_b = shape(body[:-1])
    controls = {
        "a_reference_missing_one_assertion": {"ethos": ctl_a,
                                              "rejected": ctl_a["outcome"] == "rejected"},
        "b_last_step_deleted": {**ctl_b, "detected": not ctl_b["last_step_concludes_false"]},
    }
    print(json.dumps(controls), flush=True)
    ok = (len(rows) == 15 and all(r["pass"] for r in rows)
          and controls["a_reference_missing_one_assertion"]["rejected"]
          and controls["b_last_step_deleted"]["detected"])
    payload = {
        "status": "PASS" if ok else "FAIL",
        "z3_version": run([Z3, "--version"], 60)["first_line"],
        "cvc5_version": run([CVC5, "--version"], 60)["first_line"],
        "cvc5_binary_sha256": sha(Path(CVC5).read_bytes()),
        "ethos_binary_sha256": sha(Path(ETHOS).read_bytes()),
        "cpc_signature_sha256": {f: sha((SIGS / f).read_bytes())
                                 for f in ("Cpc.eo", "expert/CpcExpert.eo")},
        "rows": rows,
        "controls": controls,
    }
    OUT.write_text(json.dumps(payload, indent=2) + "\n")
    print("STATUS", payload["status"])
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
