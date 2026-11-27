# The cost of destruction-proofness and withholding-proofness in production games

**Status: PROVED** (written proofs in the paper; the supplement checks particular identities, finite instances and numerical values, and none of it is part of a proof). One gap is stated as open: the optimal single-owner order in n and d. Reviewed by AI models only (Codex and Claude referee passes); no human referee has read it.

## The result
Owners report resources to a monotone, concave, degree-one homogeneous technology. A payment rule has *factor κ* if total payments never exceed κ times production while every coalition gets at least its stand-alone production. Equivalently, dividing by κ gives a budget-balanced rule in the 1/κ-approximate core.

- **Every coalition protected, d resources.** The optimal worst-case factor is exactly (d+1)/2 under destruction-proofness and exactly 1 + c(d−1) under withholding-proofness, where c(2 − e^{−1/c}) = 1 and c ≈ 0.543. Explicit rules attain both, and the Leontief technology makes both tight.
- **Single owners, min of K linear forms** (production programs, flow networks). Destruction-proof factor (1+o(1)) log K / log log K, tight even on acyclic networks with one owner per edge. The explicit value is 17.1 at K = 10^6.
- **Single owners, general concave homogeneous technology with n owners.** At most min{(d+1)/2, n√(2/(n+1)), 1+2√d}. The optimal order is open between log/loglog and the square root.

## Contents
- `paper/`: the manuscript (`manuscript.tex`, `manuscript.bib`) and `manuscript.pdf` (32 pages, acmart `acmsmall` layout with a neutral title page), rebuilt with no undefined references.
- `supplement/`: the supplement (programs, outputs, README, `SHA256SUMS`).
- `checks/`: the 26 Nov 2026 run (stdout and JSON of every program).
- `lean/`: a self-contained Lean 4 project (library `WithholdingNetworks`); see *Lean* below.
- `companion_supplement/`: an earlier, longer (74-page) indexed supplement with results not in the paper (finite-pool mechanisms, network rules, fixed-mask architecture barriers, finite sampling); a front note maps the parts the paper supersedes. Own README, programs and outputs.

## What was checked (26 Nov 2026)
| Program | Result |
|---|---|
| `SHA256SUMS` of the supplement | all 37 files OK |
| `table2_finite_K/finite_K_values.py` (Table 2) | JSON byte-identical to the shipped output |
| `section3_all_coalitions/check_dimension_rules.py` | byte-identical |
| `section3_all_coalitions/check_finite_obstruction_and_floor.py` | byte-identical |
| `appendixF_worked_example/check_worked_example.py` | byte-identical to `WORKED_EXAMPLE_EXACT.json` |
| `single_owner_bounds/REPRODUCE.py` (five exact verifiers) | 5 × PASS |
| `single_owner_replay/.../replay.py` (five finite checks) | 5 × PASS |

## Reproduce
See `supplement/README.md`. Each program runs in under about a minute (Python ≥ 3.8; numpy and scipy only for `section3_all_coalitions/`).

To rebuild the PDF, run `latexmk -pdf manuscript.tex` in `paper/`. It needs `acmart.cls` and `ACM-Reference-Format.bst`, which ship with TeX Live and are not included here.

## Lean
`lean/` is a Lean 4.32.1 + Mathlib (v4.32.1) project. There is no `sorry`, `admit`, `native_decide` or new axiom, and `#print axioms` for every main theorem (`lean/Audit.lean`) shows only `propext`, `Classical.choice` and `Quot.sound` (`lean/BUILD_AND_AXIOMS.txt`). `lean/STATEMENTS.md` and `lean/STATEMENTS_EARLIER.md` map each Lean name to the paper. `lean/STATEMENT_REVIEW.md` is a model review (by an AI model, not a human referee) of the statements against the paper; its verdict is yes, with stated gaps.

Formalised: Prop 3.3 and D_d^DP ≥ (d+1)/2; D_d^WP ≥ 1+c(d−1) (d ≥ 2) in the proof's finite form, by a different proof (Lemmas B.1–B.3 not formalised); c; Thm 4.1 except asymptotics; Prop 4.5 for all 𝔉_d; Prop 5.1 on the paper's instance; Prop F.1(a); Lemma 4.7; App. E's finite bound and cut count; Table 2's lower column for Leontief institutions with k ≤ K resources. Lean certifies 1.3152, 1.9684, 2.2954, 2.9931, 4.6556, 8.3305, 14.6618; the paper prints these rounded down (1.31, 1.96, 2.29, 2.99, 4.65, 8.33, 14.66). Not formalised: Props 3.2/3.4, Cor 4.2, Thm 4.3, Thm 4.6 and all asymptotics, Prop E.1, F.1(b), Obs 2.3, d = 1.

The WP lower bound's hypothesis is satisfiable: the rule y_o = T·b_o/C_{j(o)} satisfies it with κ = d (checked by hand and in exact random tests; not in Lean).

Build, from `lean/`: `lake exe cache get && lake build`.

## Not included / not done
- The acmart class and bibliography style (third-party; in TeX Live).
- No third-party papers.
- The Lean gaps listed under *Lean* above.

## Changes in this copy
The author block (name, city and e-mail) was removed, and the title-page footer and publication-metadata block were removed from the page style (the preamble now sets a neutral acmart page style). The AI-use appendix was shortened to one sentence. In the supplement, one program directory was renamed to `paper5/truthful_cooperation/package_2026-10-14/`; the path string in its `replay.py` and the README were changed to match, the recorded path and the new `replay.py` hash were updated in `outputs/single_owner_replay.json` (and its copy in `checks/with_out/`), and `SHA256SUMS` was regenerated for the three changed files. `replay.py` was re-run from a fresh copy on 26 Nov 2026 after the rename: 5 × PASS, with outputs equal to the shipped ones apart from timings, paths and that hash.

## Licence and credits
Code is MIT (`LICENSE`); text is CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Codex, OpenAI, helped develop the payment rules and the proofs; Claude Code, Anthropic, helped check the proofs and assemble the manuscript); not independently refereed.
