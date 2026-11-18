# Monotone core selection on totally balanced and exact games: a padding impossibility and five-player K₂,₃ families

**Status**
- **Theorem A: PROVED.** Hand proof, exact checks for n = 4..8, and a **Lean** formalization for every n ≥ 4 (`lean/PaddingHC.lean`; axioms `propext, Classical.choice, Quot.sound` only).
- **Theorems C and C\*: PROVED.** Written proofs, read by one AI model (Codex); not refereed.
- **Theorem B: PROVED (computer-assisted).** It rests on 146,894 exact rational Farkas certificates, re-verified today.
- **Open:** whether a one-coalition monotone core selection exists on all five-player exact games.

## The result (`note/main.pdf`, 11 pages)
A core selection is *one-coalition monotone* if raising one coalition's worth never lowers the payoff of any member of that coalition. This applies to pairs where both games are in the class.

- **Theorem A.** For every n ≥ 4 there is no one-coalition monotone core selection on totally balanced n-player games. The proof pads the Housman–Clark (1998) four-player family with null players, who must be placed inside the raised coalitions. The base game is exact; the raised games are totally balanced but not exact.
- **Theorems C and C\*.** For families of games joined by protected block arcs, a (shifted) envelope balancedness condition gives core points that rise on every block. Neither theorem needs exactness, and grand worths are arbitrary.
- **Theorem B.** In each of the 20 sharp five-player K₂,₃ symmetry classes, every family of five exact games with the protected relations satisfies condition (c\*) for the shift player i\* = 0. Grand worths are arbitrary. So no K₂,₃ obstruction exists in these classes.

Theorem B does not give a selector on all five-player exact games: safety is a per-family property. See §5 of the note.

## What was checked (26 Nov 2026, on the copies in this folder)
| Check | Result |
|---|---|
| `theorem_B/verify_certs_strict.py certs/*.json.gz` (independent verifier: Fractions only, imports none of the generator) | 1,291 balanced-weight vertices re-enumerated. 44/44 files verified: 146,894 certificates, 0 missing, 0 extra, 0 invalid, all 20 orbits covered. Output `verify_all_strict_rerun_2026-11-26.jsonl` is **identical** to the archived `verify_all_strict.jsonl`. |
| Tamper test (made in scratch, not shipped): one multiplier changed by +1/7, and one certificate deleted | Both rejected (`invalid: 1`; `missing: 1`). See `theorem_B/tamper_test_2026-11-26.jsonl`. |
| `theorem_A/padding_check.py` (exact, n = 4..8) | PASS. The JSON is byte-identical to the archived run. |
| `theorem_A/indep_check.py` (independent re-check in its own exact simplex; prints results, no asserts) | For n = 4, 5: base game exact; each w_l totally balanced and not exact; the selection LP for {v, w₂, w₄} infeasible; every pair feasible (`indep_check.log`). |
| Lean `PaddingHC.theoremA` | Builds; standard axioms only. |

The generator itself (`common.py`, `farkas.py`, `run_orbit.py`; HiGHS via SciPy, about 25 CPU-minutes) was not re-run, because the verifier does not depend on it.

## Reproduce
- **Verify certificates:** `cd theorem_B && python3 verify_certs_strict.py certs/*.json.gz` (standard library only; a few minutes).
- **Theorem A checks:** `cd theorem_A && python3 padding_check.py` (needs NumPy, SciPy, SymPy).
- **Lean:** put `lean/PaddingHC.lean` in a Lake project on Lean 4.32.1 with Mathlib and run `lake env lean PaddingHC.lean`.

## Inputs taken from elsewhere
`theorem_B/inputs/` holds two files copied from the author's separate project repository (`exact-game-monotone-selection`, results folder):
- the 1,291 balanced-weight vertices. Only the generator uses them; the verifier re-derives them.
- the 20 sharp-orbit representatives.

The classification that defines "sharp" (4,440 configurations reduced to 20 orbits) belongs to that repository and was **not** re-run here. Theorem B holds for the 20 listed topologies as given.

## Not included / not done
- `note/sources/` from the working folder: copyrighted PDFs and text extracts of Young 1985, Rabie 1981 and Biswas et al. 1999. They are cited only.
- The working session logs, the floating-point search runs and the Section 4 example files. None is part of a proof.
- **Lean for Theorems B, C and C\*.** A verified Farkas-certificate checker would take weeks; not attempted.

## Risks and decisions for Max
- **Novelty of Theorem A is thin.** Housman and Clark's printed four-player games are already totally balanced, and Young's five-player games may be too. The new part is noticing this and the null-player padding for every n.
- **Overlap.** The note overlaps with the SD-prenucleolus folder (`../sd-prenucleolus-counterexamples`, the July manuscript's §7 "Do exact games escape?") and with the P4+P5 exact-games paper. Decide: separate note, or merge.
- **Registry is stale.** The `selector_protected_cycles` registry lane still says 5/20 orbits; it is 20/20.
- **Review.** Review was AI-only. A model review is not a referee report.

## Licence and credits
Code (Python, Lean) is MIT (`LICENSE`); text, certificates and data are CC BY 4.0 (`LICENSE-TEXT`).
Author: Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Fable 5.2, Claude Opus 5.5; OpenAI Codex: model not recorded) under the author's direction; not independently refereed.
