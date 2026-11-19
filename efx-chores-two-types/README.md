# EFX for indivisible chores with two agent types and two costs

**Status: PROVED** (a constructive proof in the paper that does not depend on computation). The Lean file certifies the integer capacity cover and the local deletion inequalities; the Python programs test the construction. Reviewed by AI models only; no human specialist has read the proof.

## The result
**Theorem 1.** Suppose agents have at most two distinct additive cost functions and every chore cost lies in one common pair {α, β} with 0 < α ≤ β. Then a complete EFX allocation exists, for any number of agents and chores. For rational costs it can be found in polynomial time.

**Corollary 2.** For n ≥ 4, three is the smallest number of distinct positive costs in a two-type instance without an EFX allocation. The examples showing that three costs suffice are He and Tao's (2026).

## Contents
- `paper/`: the anonymized manuscript (references inline) and `manuscript.pdf` (7 pages), rebuilt with no undefined references.
- `supplement/`: `verification/` (allocator, grid checks, boundary checks, mixed-bundle checks, a symbolic isl audit, `G3MixedCover.lean`), README, `SHA256SUMS`.
- `checks/`: the 26 Nov 2026 run logs.

## What was checked (26 Nov 2026)
| Check | Result |
|---|---|
| `SHA256SUMS` of the original upload ZIP contents | all 11 files OK |
| `g3_allocate.py 5 2 5 9 1 0 3` | prints the seven-agent example of Section 2 |
| `g3_full_check.py`: 288,848 complete-grid instances (n = 2..7) plus 8,000 random ones, every single-chore deletion | "all inventories and EFX deletions passed" (24 s) |
| `g3_review_boundaries.py`: 69,768 cases at exact rational ratios on both sides of the ties | pass (7 s) |
| `g3_mixed_check.py`: 214,890 gate cases and 58,241 continuous profiles | pass (26 s) |
| `g3_proof_review.py`: symbolic audit with libisl, plus a negative control | `"result": "pass"` (needed `DYLD_LIBRARY_PATH=/opt/homebrew/lib`, because the default library search found an x86_64 libisl) |
| `lean verification/G3MixedCover.lean`, Lean 4.32.1, core only | compiles; `#print axioms`: `all_table_removals` uses no axioms, `marks` uses propext and Quot.sound, `capacity_cover` and `orient` use propext, Classical.choice and Quot.sound; no `sorry` |

## Reproduce
```sh
cd supplement
python3 verification/g3_full_check.py      # likewise for the other scripts listed above
lean verification/G3MixedCover.lean        # Lean 4.32.1, no Mathlib
```

## Not included / not done
- No third-party papers. He–Tao (arXiv:2606.08872) and Aziz et al. are cited only.
- The Lean file covers only the finite capacity and local-inequality steps, not the full theorem.

## Changes in this copy
The byline, address and e-mail were removed. The AI declaration was shortened to one sentence, which keeps the fact that Codex helped develop the construction and the proofs. In the supplement, the name was removed from `LICENSE` and `README.md` and `SHA256SUMS` was updated.

## Licence and credits
Code is MIT (`LICENSE`); text is CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Codex, OpenAI, helped develop the construction and the proofs; Claude Code, Anthropic, assisted with checking and drafting); not independently refereed.

## Internal notes (remove before publishing)
- Check before publication that He–Tao is still a preprint.
