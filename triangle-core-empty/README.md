# Asymptotic core emptiness in a random three-sided assignment market

The argument is a 117-page manuscript (`paper/main.pdf`, dated 17 November 2026). Two inequalities in the proof are computer-assisted, using interval-arithmetic certificates with independent re-implementations; these were re-run on 26 Nov 2026 (below).

## The result
There are three sectors of q agents. Each of the 3q² cross-sector pairs has an independent U[0,1] value, and a team (one agent per sector) is worth the sum of its three pair values. Let T be the best total value of an assignment into teams, LP* the optimum of the fractional relaxation, and D = LP* − T. D is the minimum outside subsidy that makes the grand coalition stable, and the core is nonempty exactly when D = 0.

**Theorem.** As q → ∞:
- E D ≥ (0.0501 − o(1)) q^{1/3};
- D / E D → 1 in probability;
- exp(−Cq) ≤ P(core nonempty) ≤ exp(−c q^{1/3}) for some constants c, C > 0 and all large q. In particular, the core is empty with high probability.

The normalized fractional deficit (3q − LP*)/q^{1/3} converges in mean square to the minimum expected root cost of an invariant perfect matching on the limiting Poisson hypertree. The bounds on that constant are 6^{1/3}Γ(4/3) and 2.2519. The proof imports Frieze–Pegden–Tkocz, Discrete Appl. Math. 287 (2020), Theorem 2(b).

## Contents
- `paper/`: the anonymized manuscript sources (`main.tex`, `macros.tex`, `sections/`, `NOTATION.md`) and `main.pdf` (117 pages), rebuilt with no undefined references. The source is the original, unchanged; it has no author line.
- `supplement/`: the rest of the original repository: proof notes, the claims register, certificates, simulations, failed routes and the dated ledger. Start with `supplement/README.md`, then `supplement/lemmaC/round3/MAIN_THEOREM.md` and `supplement/lemmaC/round3/CLAIMS.md`.
- `checks/`: the 26 Nov 2026 certificate re-runs.

## What was checked (26 Nov 2026)
All 15 runs below were made on a copy of `supplement/` (Python 3.10.14, numpy 2.2.6, mpmath 1.3.0, python-flint 0.9.0). Each exits 0, and every exact endpoint equals the archived one. The logs are in `checks/tri_out/`.

| Certificate | What it bounds | Result (26 Nov) |
|---|---|---|
| `lemmaC/round3/cert/cert.py` run A (h = 2⁻¹⁰, 8 stages) | tree cost c* ≤ 11287/5000 | certified; final endpoint 5083169753472325/2⁵¹, as archived (51 s) |
| `cert.py` run B (h = 2⁻¹², 10 stages) | c* = 9·E X ≤ 2.2519 for every fixed point | certified; final endpoint 5070798458058397/2⁵¹ ≤ 22519/10000, as archived (504 s under load; archived 149 s) |
| `check_float.py`, `test_small.py`, `test_rexp.py` | float cross-check; direction checks; verified exp | pass; 0 failures of 40,000 (exp) and 160,000 (basic operations) |
| `final/certI/certify_rigorous.py` on `w_K5_e10.json` | Ψ₀ ≤ −3.84751328322, so −Ψ₀/θ ≥ 2.30224586 (integer bound) | certified at β = 2.30, 2.302, 2.3022, 2.30224; exact endpoint −1162839537350571633950917/2⁷⁸, as in `NOTES.md` |
| `certify_rigorous.py` on `w_K5_e25.json` (second certificate) | −Ψ₀/θ ≥ 2.30113 | as archived (not certified at 2.30224, as expected for this weaker witness) |
| `constants_rigorous.py` (export and `--fresh`) | perturbed exponent with shared-pair error, β = 2.302 | ≤ −0.0001648848, NEGATIVE (certified), as in `NOTES.md` |
| `test_defect_and_replacements.py 100000` | reproduces the mpmath `iv.exp`/`iv.log` enclosure defects that the certificates avoid | reproduced; replacements 0 failures |
| `lemmaC/independent/cert_integer.py` (Arb) | corrected market exponent at β = 2.302 | [−0.0001680096, −0.0001679879] < 0, as archived |
| `cert_fractional.py`, fine and coarse (Arb) | tree cost | ≤ 2.250535 (fine) and ≤ 2.251428 (coarse), both ≤ 22519/10000; endpoints as archived |
| `cert_fractional_checks.py`, `check_cylinders.py` | moment recurrence, cell enclosures; Theorem 6.7 root-independence on 7,776 patterns | pass |

These runs check only the two computer-assisted inequalities. They say nothing about the analytic parts of the proof: variance, transfer, local convergence and the probability bounds.

## Reproduce
Python 3 with numpy, scipy and mpmath 1.3.0, plus python-flint 0.9.0 for `lemmaC/independent/`. The commands are in `supplement/lemmaC/round3/cert/CERTIFICATE.md` (section 8), `supplement/lemmaC/round3/final/certI/NOTES.md` and `supplement/lemmaC/independent/README.md`.

## Not included / not done
- A human read of the 117 pages, and a specialist check. This is the main gap.
- Lean. The core of the proof is analytic and probabilistic (local weak convergence, concentration, a recursive distributional equation), and there is no finite core to certify in reasonable time.
- The simulation runs under `gate1/`, `gate1_ext/` and `lemmaC/` (floating point, not part of the proof).
- No third-party papers. Frieze–Pegden–Tkocz and the other cited works are referenced only.

## Hygiene applied to this copy
- Git history is not included.
- Absolute local paths in logs and notes were replaced by `<local>`. Some shell scripts that hard-code an interpreter path therefore need editing to run.
- First-name references to the author in `LEDGER.md` and `PLAN.md` were replaced by "the author".
- The repo had no licence file; `LICENSE` and `LICENSE-TEXT` were added.

## Licence and credits
Code is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Anthropic Claude: a multi-agent Claude Code run; OpenAI Codex: reads of the component proofs and of the manuscript, recorded in `supplement/lemmaC/round3/codex/`) under the author's direction; not independently refereed.

## Internal notes (remove before publishing)
- On 13 Nov the author had the status notes removed from that public repo. Decided 26 Nov: this README drops them too (status line and "claimed" labels removed, matching the public repo); the AI-use sentence under Licence and credits stays.
- Page count: the brief and the 12 Nov memory note say 121 pages. The current repository manuscript (17 Nov 2026) is 117 pages, and that is what is here.
- The manuscript has no AI-use statement of its own. The README line above is the only one; consider adding a sentence to the paper.
