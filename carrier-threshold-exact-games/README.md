# Carrier threshold for exact games: true through six players, false at seven

**Status.**
- Seven-player counterexample: **PROVED** (elementary hand proof) and **Lean-certified** (`lean/Carrier.lean`, axioms `propext, Classical.choice, Quot.sound` only).
- Through-six theorem: **PROVED** (written proof, plus a small exact replay of its one finite classification step). Reviewed only by AI models (Codex-side audit, 5 Sep 2026); not refereed.

## The result
For an exact TU game, a core point ψ and a proper non-singleton target S (P = N∖S), let
- γ_S(ψ) = min over nonempty proper C ⊂ S of [s(P∪C) − s(C)], where s(T) = ψ(T) − v(T);
- η_S(ψ) = max gain x(S) − ψ(S) over core points x with x ≥ ψ on S.

**Theorem 1.** η_S(ψ) ≥ γ_S(ψ) for every exact game with at most six players.

**Theorem 2.** The game v(T) = min{0, a(T), b(T)} with a = (−3,1,3,−1,2,−1,−1) and b = (3,−2,0,−1,−1,−1,2) is exact, and S = {1,2,3} gives:
- (γ, η) = (1, 0) at ψ = 0;
- (γ, η) = (3/4, 0) at its normalized-Lmin point a/4.

Null padding extends the failure to every n ≥ 7.

The full statement and proofs are in [`note.md`](note.md).

## What was checked (26 Nov 2026)
| Check | Result |
|---|---|
| `verify_n7_exact_carrier_counterexample.py`: integer check of all 128 coalition values, the carrier differences, the zero-cost eta dual and the balanced identity (degree 3, rank 7) | PASS |
| `verify_n7_exact_carrier_counterexample_leximin.py`: exact rational leximin (two-phase exact simplex, `exactlp.py`), plus the hand Maschler strata | PASS: φ = a/4 |
| `verify_n7_exact_carrier_dummy_extensions.py --max-n 12` | PASS for n = 7..12 |
| `verify_n7_exact_carrier_structure.py`: core = conv{0,a,b}, three generators needed | PASS |
| `verify_n7_exact_carrier_family.py`: the two-parameter robust wedge, at representative points | PASS |
| `verify_n6_three_level_matrix_classification.py`: exact replay of the reduced-matrix classification used in Lemma 6 | PASS |
| Lean `counterexample_zero`, `counterexample_phi`, `stage1`–`stage3` | builds; only standard axioms |

The scripts are unmodified copies from the source archive. Outputs are in `outputs/`.

## Reproduce
- Python: `sh run_all.sh` (Python ≥ 3.10; SciPy is needed only because `leximin.py` imports it).
- Lean: put `lean/Carrier.lean` in a Lake project on Lean 4.32.1 with Mathlib, then run `lake env lean Carrier.lean`.

## Not included / not done
- **Full proof of Lemma 6.** The note gives Lemma 6 (the rank-six classification) as a detailed sketch. The full case analysis is in the author's unpublished 120-page `paper3` manuscript (`sections_leximin.tex`), which is not included here, and is replayed by the exact verifier. The case analysis should be written out before submission.
- **The large redundant six-player audits.** These are a 1,489-orbit exact-cone census (C++ plus Python) and a 65,133-support scan. They are not needed by the written proof and were not re-run.
- **The archived five-player LP computation (43 orbits).** The note replaces it, for exact games, with a null-padding argument (§4, Assembly). That computation also gave a strengthening of the five-player case to totally balanced games, which is not claimed here.
- **Lean for Theorem 1 (through six) and for general n ≥ 7.** Both are formalizable but are days of work and add little over the hand proof.
- **Third-party papers.** None are included (Studený–Kratochvíl 2022; Laplace Mermoud–Grabisch–Sudhölter 2023, free at arXiv:2507.05898). They are cited only.
- **Priority.** Searches were focused, not exhaustive. A specialist check (MathSciNet/zbMATH) is still needed before any "first" claim.

## Licence and credits
Code (Python, Lean) is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`).
Author: Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol, gpt-6-astra) under the author's direction; not independently refereed.
