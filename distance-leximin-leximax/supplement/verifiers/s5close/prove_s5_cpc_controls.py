#!/usr/bin/env python3
"""Negative controls for prove_s5_cpc.py, on the configuration of Proposition 19(a).

  1. At target 49/100 the system is satisfiable: cvc5 answers `sat`.
  2. At target 1/2 the proof is accepted by Ethos against its own formula.
  3. The same proof is rejected when the reference formula has no assertions
     (so the `reference` check ties every assumption to the formula).
  4. The same proof with the conclusion of its last step changed from `false`
     to `true` is rejected by Ethos.
  5. The same proof with its last step deleted is still accepted by Ethos;
     prove_s5_cpc.py catches this case with its own last-step test, which
     this control confirms.
Writes output/s5_cpc_controls.json.
"""
import json
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

import prove_s5_cpc as P  # patches z3.Sum on import, as in the main run

R, C, TBL = (3, 2), (1, 4), [[1, 2], [0, 2]]


def formula(target):
    return "(set-logic QF_LRA)\n" + P.closecfg3.Prog3(R, C, TBL, target, anchors=False).s.to_smt2()


def ethos(tmp, ref_text, body):
    ref = tmp / "ref.smt2"
    ref.write_text(ref_text)
    w = tmp / "w.eo"
    w.write_text(f'(include "{P.SIGS / "Cpc.eo"}")\n(include "{P.SIGS / "expert" / "CpcExpert.eo"}")\n'
                 f'(reference "{ref}")\n' + "\n".join(body) + "\n")
    out, err, code, _ = P.run([P.ETHOS, str(w)], 900)
    return {"first_line": P.first(out + err), "exit_code": code}


def last_false(body):
    return bool(body) and body[-1].startswith("(step ") and body[-1].split()[2:3] == ["false"]


def main():
    res = {}
    with tempfile.TemporaryDirectory(prefix="s5cpcctl-") as tmp:
        tmp = Path(tmp)
        f49 = tmp / "f49.smt2"
        f49.write_text(formula(F(49, 100)))
        out, err, code, _ = P.run([P.CVC5, "--strict-parsing", "--tlimit=600000", str(f49)], 660)
        res["1_target_49_100_cvc5"] = P.first(out + err)
        text = formula(P.TARGET)
        f = tmp / "f.smt2"
        f.write_text(text)
        out, err, code, _ = P.run([P.CVC5, "--strict-parsing", "--produce-proofs", "--proof-pedantic=1",
                                   "--no-proof-allow-trust", "--dump-proofs", "--tlimit=600000", str(f)], 660)
        lines = out.splitlines()
        assert lines[0] == "unsat" and lines[1] == "(" and lines[-1] == ")"
        body = [ln for ln in lines[2:-1] if not ln.startswith("(declare-const ")]
        res["2_genuine_proof"] = ethos(tmp, text, body)
        res["2_genuine_last_step_false"] = last_false(body)
        empty_ref = text[: text.index("(assert")] + "(check-sat)\n"
        res["3_reference_without_assertions"] = ethos(tmp, empty_ref, body)
        tampered = body[:-1] + [body[-1].replace(" false ", " true ", 1)]
        res["4_last_conclusion_changed"] = ethos(tmp, text, tampered)
        res["5_last_step_deleted"] = ethos(tmp, text, body[:-1])
        res["5_last_step_deleted_last_step_false"] = last_false(body[:-1])
    ok = (res["1_target_49_100_cvc5"] == "sat"
          and res["2_genuine_proof"]["first_line"] == "correct" and res["2_genuine_last_step_false"]
          and res["3_reference_without_assertions"]["exit_code"] != 0
          and res["4_last_conclusion_changed"]["exit_code"] != 0
          and not res["5_last_step_deleted_last_step_false"])
    res["status"] = "PASS" if ok else "FAIL"
    (P.ROOT / "output" / "s5_cpc_controls.json").write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps(res, indent=1))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
