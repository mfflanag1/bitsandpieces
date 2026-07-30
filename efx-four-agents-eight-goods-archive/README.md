# EFX for four additive agents and eight goods (archive pointer)

**Status: PROVED, conditional and computer-assisted, as a hybrid of Lean and an SMT proof checker.** The existence statement is now **subsumed** by Alkassar, Fouz and Mehlhorn (four agents, up to nine goods; see Priority below). This folder is a pointer with corrected framing. The proof itself lives in the public repository [github.com/mfflanag1/efx48-hybrid-proof](https://github.com/mfflanag1/efx48-hybrid-proof), release [`v1.0.1`](https://github.com/mfflanag1/efx48-hybrid-proof/releases/tag/v1.0.1). A cleaned copy of the release's small files (the Lean sources and scripts byte-identical to the tag) is in [`release_v1.0.1_cleaned/`](release_v1.0.1_cleaned/) (added 26 Nov 2026, 1.7 MB; see [`CLEANING_NOTES.md`](CLEANING_NOTES.md)). The public repository itself was not modified.

## What v1.0.1 claims

Every additive instance with four agents, eight indivisible goods and nonnegative real valuations admits a complete EFX allocation.

The proof runs in five steps:
1. A uniform perturbation reduces to strictly positive valuations.
2. Published smaller-case theorems and a structural reduction narrow every possible counterexample to eight "terminal ranking cells".
3. Each cell is encoded as exact linear real arithmetic over the 1,701 partitions of eight goods into four nonempty bundles, with ownership given by perfect matchings.
4. cvc5 produces a CPC proof of unsatisfiability for each cell.
5. Ethos checks each of those proofs.

## What the Lean actually kernel-checks

The Lean project is `formal/efx48` at tag v1.0.1, commit `a07e6c8`, on Lean 4.32.1 with Mathlib v4.32.1. **It proves a conditional theorem, not the full result.**

| Lean declaration | What it says |
|---|---|
| `EFX48.admitsEFX_4x8_of_standard_published_inputs_nonnegative` | Assume three hypotheses: (i) `FourAgentSevenGoodStandardInput`, every positive additive 4-agent, 7-good instance has EFX (Mahara); (ii) `ThreeAgentSevenGoodStandardInput`, the three-agent, seven-good input from Chaudhury–Garg–Mehlhorn; (iii) `EightTerminalCellsUnsat`, a `Prop` saying none of the eight terminal cells has a counterexample. Then every nonnegative 4-agent, 8-good additive instance admits EFX. |
| `EFX48.admitsEFX_4x8_of_standard_published_inputs` | The same theorem for strictly positive weights. |
| `EFX48.favorite211_cell_unsat_of_anchored_contested_favorite` | One terminal cell (the 2+1+1 favourite cell) is empty, *assuming* a further hypothesis `AnchoredContestedFavoriteLemma`. |
| `EFX48.admitsEFX_of_injective_favorites_of_card_le_twice` | If the agents have distinct favourite goods and m ≤ 2n, an EFX allocation exists. This is folklore-easy. |

**Not in Lean:**
- the eight terminal-cell UNSAT proofs (cvc5 CPC proofs, 13.8 million proof lines, 1.668 GB uncompressed, checked by Ethos 0.2.3);
- the correspondence between the Lean cell predicates and the SMT formulas, which rests on an independent Python parser plus hand review;
- both published input theorems, which enter as hypotheses.

The trust base is therefore Lean and Mathlib, plus Ethos with its pinned CPC signature, the parser and the hand-checked bridge, and the two cited papers. A fully kernel-closed version does not exist. It would be a months-sized project, so calling this a "proof-verification methods note" would overstate it.

## Axiom audit, re-run 26 Nov 2026 (read-only)

- Made a scratch copy of `formal/efx48` from the v1.0.1 checkout, with its prebuilt `.lake/build` and the same Mathlib packages. The original tree was not touched.
- `lake build --no-build` reported all 1,574 targets up to date, so the compiled files match the sources.
- `lake env lean AxiomAudit.lean`: all four declarations above depend only on `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx` and no native-computation axiom. Full output: [`axiom_audit_2026-11-26.txt`](axiom_audit_2026-11-26.txt).
- A text search of the Lean sources found no `sorry`, `axiom` or `native_decide`.
- **Fresh rebuild:** a second scratch copy of the v1.0.1 sources, with no prebuilt build and the same pinned Mathlib, ran `lake build`. Build completed successfully (1,574 jobs, about 1 min), and the axiom audit printed the same three axioms for all four declarations.
- **Caution:** a second local checkout, `efx48-hybrid-proof/formal/efx48`, has an out-of-date build. Its compiled files predate the 2 Aug source edits, and two of the four names come back "unknown identifier". The sources of the two checkouts are identical. Audit from v1.0.1 or rebuild.

Not re-run here:
- the 1.67 GB Ethos replay of the eight CPC proofs;
- the formula–CPC assumption audit.

The release notes record both as passed on 30–31 Jul 2026.

## Priority dates

| Event | Date (UTC) | Source |
|---|---|---|
| Repo created | 2026-07-30 22:53 | GitHub API |
| Release v1.0.0 published (positive weights) | 2026-07-30 23:28:56 | GitHub API; immutable release |
| Release v1.0.1 published (nonnegative weights, corrected significance wording) | 2026-07-31 01:12:18 | GitHub API; immutable release |
| Alkassar, Fouz, Mehlhorn, "Complete EFX Allocations Exist for Four Additive Agents and Up to Nine Goods", [arXiv:2608.08590](https://arxiv.org/abs/2608.08590) v1 | 2026-08-09 09:08 | arXiv listing |

The public releases predate the arXiv paper by about nine days. That supports a claim of an independent, earlier proof of the m = 8 case. It is not a claim of priority over (4, 9), and it is not a methods first: certified finite search at m = n+4 has precedent in Akrami et al.'s three-agent, seven-good monotone result, as the v1.0.1 notes already say.

## Links and hashes (v1.0.1 release assets)

| Asset | Size | SHA-256 |
|---|---|---|
| `efx48-proof-assets-v1.0.1.tar.zst` (formulas, CPC proofs, audits, replay scripts) | 152,819,650 B | `27b993694fbf28954ba3c5820f1c46a58a5539f8cc8bd8ae8a6ebfbaf06c8dee` |
| `efx48-submission-v1.0.1.pdf` (14-page paper) | 422,497 B | `7dd3f157a285762656119410e9c1203b7ad44973d511b296bc2e96042e18c88d` |
| Tag `v1.0.1` | — | tag object `bdc5662f4d4bc365fcc0fa970d0da73fc2e3659d`, commit `a07e6c8233a351bd604c5b3db65d0cb87ba5ff09` |

The GitHub asset digests match the release's `SHA256SUMS`, and the PDF at the tag has the same hash as the released PDF. The copy here (`paper/paper.pdf`) was rebuilt (see below).

## Not included, and why

- **Proof assets (1.67 GB uncompressed):** too large. They are downloadable from the release above (links and hashes in the table).
- **`review/`** (internal review notes): at the tag; links in the copied README point there.

## The cleaned copy (`release_v1.0.1_cleaned/`)

Contents: `README.md`, `CHAIN_REISSUE.md` with `verify_chain_reissue.py`, `formal/efx48/` (Lean sources, `AxiomAudit.lean`, lakefile, manifest, toolchain), `scripts/`, `audits/`, `paper/` (TeX and rebuilt PDF), `release/` (notes and `SHA256SUMS`). Fixes made in the copy only:
1. **LICENSE added** (code MIT; text and data CC BY 4.0). The public repo still has no LICENSE (GitHub reports `license: null`).
2. **Home paths stripped** from the 11 audit JSONs that contained them (the staging index said 12; the tag has 11). They now read `<workspace>/…`. **The internal hash chain was then re-issued in the copy** (Max's decision, 26 Nov): 22 recorded SHA-256 values in 8 citing files (certificates, manifests, Hall/structure/witness audits) were updated in dependency order, and nothing else changed. [`release_v1.0.1_cleaned/CHAIN_REISSUE.md`](release_v1.0.1_cleaned/CHAIN_REISSUE.md) maps every v1.0.1 hash to its cleaned hash and says how to verify both. Re-run 26 Nov: `verify_chain_reissue.py` passes on the copy and against an untouched `git archive v1.0.1`; `analyze_hall_witness_patterns.py` passes on the copy (34 witnesses, 4,386 obstructed graphs, 426 distinct graphs) and still passes on the tag. Audits that need the 1.67 GB bundle were not re-run; they read bundle files, which are unchanged.
3. **Byline and wording:** the placeholder byline was replaced by "Maxwell Flanagan" with the AI-use line. Four phrases in the paper (the artifact list and the checklist appendix) and two in `release/RELEASE_NOTES.md` were reworded, and the paper files were renamed `paper/paper.tex` and `paper/paper.pdf`. The PDF was rebuilt (14 pages, no undefined references). No mathematical content changed. The released PDF asset on GitHub is unchanged.

Still open in the public repo (not touched): the three issues above, and the README framing ("closes the first previously open four-agent additive cell beyond m ≤ n+3"), which should now credit Alkassar–Fouz–Mehlhorn (9 Aug) for m ≤ 9. The copied README carries a note to that effect at the top.

Prepared with AI assistance (Anthropic Claude: Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol, gpt-6-astra) under the author's direction; not independently refereed. This README is CC BY 4.0, Maxwell Flanagan.
