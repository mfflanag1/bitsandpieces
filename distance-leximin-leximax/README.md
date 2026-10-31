# The distance between the leximin and leximax core allocations

**Status.**
- Sections 2–5 and 7: **PROVED** (hand proofs).
- Theorem 20 (s₅ = 1/2, s₆ = 2/3): **COMPUTER-ASSISTED**. The upper bounds reduce to finite linear systems, decided by Z3 and cvc5, with cvc5 proofs checked by Ethos against the formulas.
- The new Section 7 (Proposition 24, Remark 25; added 26 Nov 2026) raises the small-n lower bounds, for example s₇ ≥ 56/65. Its numerical steps are re-checked below.

Reviewed by AI models only; no human referee has read the paper.

## The result
The leximin and leximax core allocations are the two egalitarian selections from the core. The paper measures how far apart they can be: ℓ₁ distance divided by v(N), class by class.

- **All games with zero singleton worths, n players:** the ratio is at most 2 − 2/(n−1).
- **Matching games with nonempty core:** leximin gives every player at least half of their maximum core payoff. The ratio is at most k/(k+1) when a maximum-weight matching has k positive edges, and bipartite games attain this for every k ≥ 2.
- **Three-sided assignment games:** both conclusions fail. With weights in {0, 1, 2, 3} the ratio approaches 2, and a player's leximin share can be an arbitrarily small fraction of their maximum core payoff. Additive three-sided games keep a one-third guarantee and have supremum 4/3.
- **Exact games:** the supremum s_n satisfies 2 − s_n = 2/n + O(log n / n²); s₅ = 1/2 and s₆ = 2/3 (computer-assisted); and explicit lower bounds for 7 ≤ n ≤ 48, such as 56/65 ≤ s₇ ≤ 5/3.

## Contents
- `paper/`: the anonymized current manuscript (23 pages, including the 26 Nov Section 7) with `manuscript.pdf`, rebuilt with no undefined references.
- `supplement/`: the supplementary material (rebuilt 26 Nov): constructions, five- and six-player verifiers, frozen SMT formulas and cvc5 proofs, outputs and `SHA256SUMS`. The largest file is 22 MB.
- `checks/`: logs of the 26 Nov 2026 re-run.

## What was checked (26 Nov 2026)
`SHA256SUMS` of the original supplement contents: all 219 files OK. The re-run used a copy, with Python 3.10.14, z3, cvc5 1.3.3 and Ethos 0.2.3.

| Step | Paper | Result |
|---|---|---|
| `constructions/selectors/verification/run_checks.py` | Section 5 | PASS: all 5 cases, the closure negative control and the arithmetic checks (13 s) |
| `constructions/assignment/verification/run_checks.py` | Sections 3–4 | PASS: all 8 bounded stages (60 s) |
| `verifiers/lower_bound_games.py` | Prop. 19 | PASS |
| `constructions/moderate/exact_selectors.py` | **Prop. 24 (new Section 7)** | ALL MATCH: v_m (m = 1..8) and w_{m,r} up to 14 players, recomputed from scratch with exact staged LPs (160 s) |
| `constructions/moderate/proof_steps.py` | **Prop. 24, Remark 25** | ALL PROOF STEPS OK (11 s) |
| `verifiers/s6/verify_g23_witness.py` | Prop. 19(b) | distance = 4, T = 6, ρ = 2/3 |
| `verifiers/controls.py` | A.3 | 2,961 five-player and 37,277 six-player configurations; extremal five-player system feasible at 49/100 and infeasible at 1/2; the six-player (3,3) formula becomes sat with the G(2,3) selections |
| `verifiers/s5close/batch3.py`, 6 shards | Theorem 20 (s₅), A.2 | 2,961 systems, 0 feasible, 0 errors |
| `verifiers/s5close/compare_with_archive.py` | A.2 | PASS: same configuration set, all verdicts agree |
| `verifiers/s5close/prove_s5_cpc_controls.py` | A.3 | PASS (proof-check controls with cvc5 and Ethos) |
| Regenerate the 15 six-player formulas from the direction sets | Theorem 20 (s₆), A.1 | 15/15 byte-identical to the stored formulas |
| `verifiers/s6/replay_frozen_formulas.py` | A.1, A.3 | STATUS PASS: hashes match; Z3 and cvc5 answer unsat; Ethos accepts the stored cvc5 proofs (213 s) |
| `verifiers/s6/recheck_stripped_formulas.py` | A.1, A.3 | STATUS PASS: strict re-check with the safeguards, plus controls (211 s) |
| Driver overall | | PASS. `lower_bound_games.json` and `controls.json` are byte-identical to the shipped outputs; `moderate_selectors.json` differs only in its timing fields |

## Reproduce
See `supplement/README.md`. You need z3-solver, cvc5 1.3.3 and Ethos 0.2.3 (set `CVC5`, `ETHOS`, `CPC_SIGNATURES`), then run `sh run_checks.sh`. The full run takes about 45 minutes on 8 cores.

## Not included / not done
- **`prove_s5_cpc.py` was not re-run.** It regenerates and checks cvc5 proofs for all 2,961 five-player systems, which takes about 26 minutes on 8 cores and about 2.5 GB of temporary files. The archived run's per-configuration hashes and verdicts are in `supplement/output/s5_cpc.json`, with a 13-configuration sample of formulas and proofs. The five-player systems themselves were re-decided with Z3 in this re-run.
- **The 2.5 GB of five-player proofs.** By design these are hashed and deleted, not shipped.
- **No third-party papers.**
- **No Lean formalization.** The six-player certificates are SMT proofs of up to 22 MB, and porting them is not reasonable.

## Changes in this copy
The byline, address and e-mail were removed, and the AI statement was shortened to one sentence. In the supplement:
- the name was removed from `LICENSE` and `README.md`;
- in the 15 six-player certificate JSON records and one log, the absolute home-directory prefix was replaced by `<local>`; the formulas and proofs, and their recorded hashes, are unchanged;
- in `output/p2_selectors_suite.log`, one local directory path was replaced by `<package>`;
- `SHA256SUMS` was updated for these files.

## Licence and credits
Code is MIT (`LICENSE`); text and certificates are CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
