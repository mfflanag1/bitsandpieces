# Coalition size and structured technologies in destruction- and withholding-proof production

Maxwell Flanagan, 26 November 2026. Prepared with AI assistance (Anthropic Claude: Claude Fable 5.1, Claude Opus 5.5; OpenAI Codex: gpt-6-astra) under the
author's direction; not independently refereed.

## What this is

A results note (`note.tex`, `note.pdf`, 12 pages) collecting proved results that companion the
paper *The cost of destruction-proofness and withholding-proofness in production games*
(the "flagship"). The flagship gives the exact factors when every coalition is protected:
(d+1)/2 for destruction-proofness and 1+c(d−1) for withholding-proofness, c ≈ 0.5431. None of
the results here is in the flagship. They concern:

- **coalition size s at activity arity r**: K_r(s) ≤ r·s^(r−1); K₃(s) ≥ √(s/6) (ladder B_s,
  B₆ = 493/243); K_r(s) = Ω(s^((r−2)/(r−1))); and a new finite certificate K₃(1) ≥ 11/10,
  K₃(2) ≥ 13/9 on the Fano institution;
- **resource graphs**: exact factor 3/2 for destruction-proofness of every coalition on all
  weighted graphs; 2 for withholding-proofness with marginal floors; 1+c on complete
  multipartite components; the 1+1/√2 four-vertex-path rule and its six-vertex failure;
- **common capacity**: Θ(M^(1/4)) and Θ_k(M^((k−1)/(2k))), for both conditions;
- **one common resource with a private diminishing-returns block**: exact 3/2;
- **partial recovery**: the exact frontier K_d(β,θ) = 1+(d−1)max{μ(β),θ}, flat at (d+1)/2 up
  to β₀ ≈ 0.919;
- **norm reserve cones** t−‖x‖ (L₁-embeddable norms): exact 3/2 and 1+c, dimension-free;
- **gain-only budgets**: boundary cases (5/4 for three owners; linear order under pair
  withholding-proofness; √(8D/π) sampling coefficient);
- an appendix of six exact **method obstructions** for the open arity-three problem.

## Status

**Repo note, not a paper (Max's decision, 26 Nov 2026).** The note credits Csóka and Pintér (B.E. J. Theor. Econ. 16 (2016) 143–158; MPRA 26515, 2010) explicitly as the direct antecedent of the core-versus-monotonicity conflict (Section 1, paragraph "Direct antecedent"), using the reading of their Example 3.8 recorded in `PRIOR_ART.md`. The 2016 text itself has still not been read at source.

Every statement carries a label in the note.

- **PROVED**: a complete conventional proof exists in the author's research archive (the
  31 Oct 2026 manuscript "P9" and the 17 Oct 2026 campaign proof texts). The note gives
  statements and proof sketches with file references. These proofs were read and rederived
  by AI model reviewers (Codex and Claude sessions); no human specialist has checked them.
- **CHECKED**: exact rational finite computations, re-run for this note (all PASS).
- **Lean** (`lean/`, library `CoalitionSize`, Lean 4.32.1 + Mathlib; axioms `propext`,
  `Classical.choice`, `Quot.sound`; map to the note in `lean/STATEMENTS.md`): Prop 3.4 on I_7
  for arbitrary rules on the box domain (11/10 single-owner DP/WP; 13/9 for coalitions of
  size ≤ s, s ≥ 2); symmetrisation proved, not assumed. Gaps: (i) proved for the one
  institution I_7; the step to K_3 is by definition, and K_r is not defined in Lean.
  (ii) Thm 3.2 is formalised only in its scalar part: ladder inequalities ⇒
  κ ≥ 1+2(M−1)P_{M,s}/3 ≤ B_s, with equality at M = s; also the B_s values, Q_M facts,
  B_s ≥ √(s/6) and the asymptotic. That the instance yields the inequalities is a paper
  proof, so K_3^DP(s) ≥ B_s and ≥ √(s/6) are not Lean theorems; the (2/3)Q_M branch is not
  formalised. (iii) The exact Fano-table entries and class-2 values for s = 3–5 are not
  formalised. The statements were checked against the note by a model review
  (`lean/STATEMENT_REVIEW.md`, verdict YES-WITH-STATED-GAPS).

No result failed to reproduce. One gap in the archive was filled: the 18 Nov gate report had
an unfilled `RESULTS_CLASS2` placeholder; its values are now in Prop 3.4 of the note, taken
from that gate's own output file and partly re-run. They improve the known lower bound on
K₃(s) only at s = 1 and s = 2.

## What was checked, and how to reproduce

Python ≥ 3.10, standard library (NumPy/SciPy only for the Fano LP). Run on a copy; several
checkers write JSON next to themselves.

| Check | Command (from this folder) | Result |
|---|---|---|
| P9 arity/ladder suite (6 checks, incl. a 34,440-row lifted certificate) | `python3 -I -B checks/p9_arity/reproduce.py --out OUTDIR` | 6/6 PASS |
| P9 P4 rule and P6 failure | `python3 -I -B checks/p9_arity/evidence/graph/protected_leaf_exact_replay.py`, `.../leaf_recursion_exact_check.py` | PASS |
| 17 Oct campaign, 26 curated checks | `cd checks/overnight_2026-10-17 && python3 -I -B handoff/replay_curated.py --report R.json` | 26/26 PASS |
| 11 further campaign checkers | `python3 -I -B checks/overnight_2026-10-17/handoff/run_extra.py SRC WORK OUT.json <scripts>` (script list in `checks/outputs/overnight_extra_checks.json`) | 11/11 PASS |
| Fano LP (gate script) | `python3 -B checks/fano/gate_scripts/fano_lp.py 1 3` (class 1); class 2 s = 1, 2 via `solve(2,s,…)` | values as in the note |
| Independent re-derivation of the 13-row certificate | `python3 -I -B checks/fano/independent_fano_check.py checks/fano/cert_class2_s1_tcwm.txt realisation.json` | PASS |
| Lean | `cd lean && lake build && lake env lean Audit.lean` (Lean 4.32.1, Mathlib v4.32.1) | builds in about 3 min with prebuilt Mathlib; 20 audited theorems, axioms as above (`lean/BUILD_AND_AXIOMS.txt`) |

Outputs are in `checks/outputs/` (local paths replaced by placeholders). The checker code
in `checks/` is copied unchanged from the archive, apart from one manifest field naming a
local folder.

## Not included, and why

- **Full proofs.** The archived proof texts (6–15 KB each) and the 34-page P9 manuscript are
  not reproduced; the note sketches each proof and names its source. Writing the results as
  a paper in the flagship's style is several weeks of work.
- **Lean for the analytic results** (rates, frontiers, all-profile rules) and for the
  geometric part of Thm 3.2 (general-M projective instance): not finite certificates; not
  attempted. The other finite certificates in `checks/` (class-2 values at s = 3–5, gain-only
  and positive-marginal certificates, Appendix A obstructions) are also not in Lean; see
  `lean/STATEMENTS.md`, note 9.
- **Human review** and a full priority search: not done. See `PRIOR_ART.md` for what was
  read and what must be credited (Moulin–Sprumont strong group monotonicity, Bachrach et al.
  cost of stability, Kao et al. unfolding, Csóka–Pintér, Thomson 2024).
- **Third-party material**: no papers or extracts are included. The Csóka–Pintér replication
  script was run but is not shipped because it embeds a table from that paper.
- Results that are only conjectures or failed candidates in the archive are excluded.

## Licences

Code: MIT (`LICENSE`). Text and data: CC BY 4.0 (`LICENSE-TEXT`).
