# A flow game with no source-optimal core point, and further results on protecting core maxima

**Status.**
- Twelve-owner counterexample (note, Theorem 3.1): **PROVED** (short proof with an integer dual certificate) and **Lean-certified** (`lean/FlowSideOptimal.lean`; axioms `propext, Classical.choice, Quot.sound` only).
- Theorems 4.1, 5.2, 7.1, 8.3 and Propositions 4.2, 6.1, 8.1, 8.2: **PROVED** (written proofs in the note; small cases re-checked exactly).
- Proposition 8.5 (an optimal subsidy dual must contain cycles): **CHECKED** (exact rational certificate and checker).
- All review is by AI models (an earlier Fable audit of the October text found no invalid step; this note's proofs were re-read by Claude). No human has refereed any of it.

## The result
Network `s → u → t`. Five source arcs `P, A, G, M, B` have capacities `(2, 12, 46, 62, 75)`; seven sink arcs `Q, R, D, E, F, L, N` have capacities `(6, 10, 16, 22, 24, 56, 62)`. Every arc has its own owner, and a coalition is worth its maximum flow, `min(source capacity, sink capacity)`. Then `T = 196`.
- The core maxima of the sources are `(1, 6, 23, 31, 38)`. They sum to **99**.
- Every core allocation pays the sources at most **98**. Already `x_A + x_B ≤ 43 < 44 = H_A + H_B`.
- So no core point is optimal for the source side. The sink maxima, by contrast, are attained together.

This game is the unrestricted transportation game with every unit return equal to one. Whether a side-optimal core point always exists in that game is stated as open in Núñez's 2013 Budapest slides (PDF p. 40). It is repeated in Núñez–Rafels 2015 (p. 24), Robles–Núñez 2016 (p. 2) and Robles' 2017 thesis (PDF p. 24). As far as we have checked, the example answers that question in the negative. The weights are adapted from Isbell (1959), who is credited.

The note (`note.tex`, `note.pdf`, 10 pp.) also contains material cut from the author's protection paper (folder `tree-cycle-core-maxima`, cited as a companion):
- a sharp `(T−1)/3` subsidy bound for unit-capacity flows whose paths have at most 3 arcs;
- a one-sided quota theorem;
- an exact embedding of transportation games into flow games;
- a strict bound `s_K(M) < 2(K−2)T/(K(K−1))` for every `K ≥ 3` sectors. It is sharp at `K = 3`; sharpness for `K ≥ 4` is unknown;
- a sparse description of the core, linearly many incompatible ideal faces, a broken-ring family with no size-uniform modulus, and a finite market whose optimal duals must contain cycles.

## What was checked (26 Nov 2026)
| Check | Result |
|---|---|
| `endpoint/verify_endpoint.py`: 2 × 4,096 coalition inequalities for `U`, `V`, and the subset-sum facts | PASS |
| `endpoint/check_endpoint_certificates.py` (new, independent): exact LP duality. Witnesses `U`, `V`, `Y` are in the core, and the Table 1 certificates prove every maximum | PASS: `H` as stated, max source total 98, max `A+B` 43 |
| LP re-solve (`find_endpoint_certificates.py`, SciPy/HiGHS, discovery only) | 98 and 43, reproduced |
| `short_flow/verify_initial.py`, `verify_certificates.py`: unit chains `n = 1, 2, 3` and five capacity calibrations | PASS |
| `short_flow/verify_four_sector.py`: `K = 4` coefficient identities | PASS |
| `flow_calibration/verify.py`: historical 8-case calibration (does not test Theorem 3.1) | PASS |
| `ancillary/*`: sparse core, coattainability (with z3), broken ring `b ≤ 8`, ring `b ≤ 12` (with z3), cyclic certificate | PASS |
| Lean `FlowSideOptimal.lean`: max-flow = `v`, `ideal`, `max_sources`, `max_AB`, `no_source_optimal`, `protected_zero` | builds; standard axioms only |

The checkers were copied unmodified from the source campaigns; `check_endpoint_certificates.py` and `find_endpoint_certificates.py` are new. Outputs are in `outputs/`.

## Reproduce
- `sh run_all.sh` (Python ≥ 3.10, standard library; z3 is optional).
- Lean: add `lean/FlowSideOptimal.lean` to a Lake project on Lean 4.32.1 with Mathlib. Then run `lake env lean FlowSideOptimal.lean` (about 15 s after Mathlib loads).

## Priority check (reading only, 26 Nov 2026)
**Read, free versions:**
- Núñez 2013 slides, pp. 37–41;
- Núñez & Rafels 2015 survey, accepted manuscript, pp. 22–24 (doi:10.3934/jdg.2015003);
- Robles & Núñez manuscript of 24 Nov 2016, pp. 1–2;
- Robles 2017 thesis, PDF p. 24.

All four state the question as open. None gives an example.

**Searched without finding a later answer:** Crossref, general web and arXiv, e.g. Gangam–Taherijam–Vazirani 2025 (arXiv:2502.01914; abstract only).

**Earlier campaign records (Oct 2026, not re-read today):** Sotomayor FEA working papers 2012/2013; Pérez-Castrillo–Sotomayor 2018 (states open whole-core optima for the one-unit-per-pair model, which is a different model); Apartsin–Holzman 2003; Kalai–Zemel 1980 drafts.

**Not read (no free full text found):**
- Sánchez-Soriano, López & García-Jurado 2001, doi:10.1016/S0165-4896(00)00057-3;
- Sotomayor 2002 (IJGT 31, issue dated 2003), doi:10.1007/s001820200116;
- Sotomayor 2007, doi:10.1016/j.jet.2006.02.005;
- Aparicio, Gonçalves-Dosantos & Sánchez-Soriano (online 2024, Ann. OR 356, 2026), doi:10.1007/s10479-024-06341-6 (abstract only);
- published Robles & Núñez 2019, doi:10.1111/ijet.12166;
- Thompson 1980/81.

We are not aware of an earlier counterexample, as far as checked. No "first" claim is made. A specialist check (MathSciNet/zbMATH, or Núñez herself) is still needed.

## Not included / not done
- **Third-party papers.** None are included; they are cited only.
- **Lean for the general theorems (4.1–8.3).** A general DAG max-flow/min-cut development is days of work for little gain. The chain family is infinite, so no single instance was formalized.
- **The October analytic proof of the upper bounds (loss-variable derivation).** It is summarised in Remark 3.2(iv) but not reproduced; Table 1 replaces it.
- **The general rational-capacity short-flow bound `s_{1/3} ≤ T/3`, and sharpness for `K ≥ 4`.** Both remain open. The example has subsidy zero, so it does not settle the former.

## Licence and credits
Code (Python, Lean) is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`).
Author: Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Fable 5.1, Claude Haiku 4.5, Claude Opus 5.5; OpenAI Codex: gpt-5.5 for QA, main model of the October sessions not recorded) under the author's direction; not independently refereed.
