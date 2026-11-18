# EFX for chores: results left out of the two-types paper

This folder collects results that the bi-valued chores campaign (18–19 Nov 2026) and the earlier three-agent chores campaign (Sep 2026) produced, but that are **not** in the manuscript "EFX for two agent types with bi-valued chores" (folder `../efx-chores-two-types/`). Each subfolder states its own status. In short:

| Subfolder | Claim | Status |
|---|---|---|
| [`four_agents_ten_chores/`](four_agents_ten_chores/) | A 4-agent, 10-chore instance with integer costs ≤ 12 has **no** EFX allocation, and its optimal EFX factor is exactly **15/14**. | **PROVED**: hand proof, plus a Lean kernel check over all 4^10 labelled allocations, plus a DRAT proof and two exhaustive counters. |
| [`five_agents_bivalued/`](five_agents_bivalued/) | Five agents, common bi-valued costs {1, r}: EFX exists whenever there are at most **18 chores**. | **CHECKED-NUMERICALLY** (census of about 1.24 × 10^12 chore-type multisets, plus a published insertion lemma). **Not re-run here.** |
| [`two_type_census_n6_n7/`](two_type_census_n6_n7/) | Six agents with 13–18 chores, and seven agents with 15–20 chores, two agent cost rows, bi-valued {1, r}: EFX exists for every r ≥ 2. | **CHECKED-NUMERICALLY**: 74,520 witness allocations. The witness coverage was **re-checked here** with an independent script. |
| [`active_boundary/`](active_boundary/) | Lemma: for a fixed allocation, an interior ratio p/q > 2 at which its EFX status changes satisfies 1 + p + (n−1)q ≤ m. The bound is sharp. | **PROVED**: written proof, and the integer counting step is in Lean. |
| [`three_agent_trivalued/`](three_agent_trivalued/) | Three agents, at most 11 chores, all costs in one common palette {α < β < γ}: EFX exists. | **CHECKED-NUMERICALLY, in tiers. Weakest exactly where it is new (m = 9–11).** Manuscript plus Lean helper lemmas. Not re-run here. |

Conventions: chores, additive, strictly positive costs. An allocation X is EFX if c_i(X_i \ {e}) ≤ c_i(X_j) for all i ≠ j and every e ∈ X_i, and α-EFX if c_i(X_i \ {e}) ≤ α·c_i(X_j). With positive costs, EFX₀ and EFX⁺ coincide.

---

## 1. Four agents, ten chores, costs at most 12 (no EFX; optimal factor 15/14)

There are two agent types, two agents each, and four chore classes:

| | H (×3) | B (×3) | C (×3) | D (×1) |
|---|---:|---:|---:|---:|
| agents 0, 1 (type I) | 12 | 1 | 8 | 7 |
| agents 2, 3 (type II) | 12 | 8 | 1 | 7 |

The matrix is in [`instance.json`](four_agents_ten_chores/instance.json), and the hand case argument is in [`Q12_ARGUMENT.md`](four_agents_ten_chores/Q12_ARGUMENT.md). The upper bound comes from an explicit allocation: type I gets {B,C,D} and {H,B,B}, and each type-II agent gets {H,C}. The lower bound is a two-case argument on the H chores.

Context:
- This is a small-integer specialisation of the ten-chore obstruction of Qin, Fang, Li, Liu and Chen, [arXiv:2611.07468](https://arxiv.org/abs/2611.07468), Appendix D. Their integer version uses costs near 10^7, and its factor is about 1.1026.
- The case split adapts their argument.
- **Not established:**
  - priority for this exact matrix;
  - whether 12 is the smallest possible maximum cost.
- Whether some 4-agent, 9-chore instance has no EFX allocation remains open, so m*(4) ∈ {9, 10}.

Verification:
- **Lean (kernel-checked, re-run 26 Nov).** Three theorems, each over all 1,048,576 labelled allocations `Fin 10 → Fin 4`:
  - `chores410_no_EFX`: no allocation is EFX;
  - `chores410_no_alphaEFX_below`: no allocation is α-EFX for any rational α < 15/14;
  - `chores410_alphaEFX_attained`: the hand-proof allocation is 15/14-EFX.
  See [`lean/`](lean/) and [`lean/STATEMENTS.md`](lean/STATEMENTS.md). No symmetry reduction is used: the kernel evaluates a Boolean checker on every allocation, split into 256 chunks, and a general lemma proves the checker sound.
- **Independent counter, written 26 Nov** ([`check_4x10.py`](four_agents_ten_chores/check_4x10.py) → [`check_4x10_output.json`](four_agents_ten_chores/check_4x10_output.json)): 0 of 1,048,576 allocations are EFX; the optimum is 15/14; 432 labelled allocations attain it. 5 s with NumPy.
- **Original campaign checks** ([`original_checks/`](four_agents_ten_chores/original_checks/)):
  - a CNF with 1,340 variables and 7,176 clauses, and its CaDiCaL DRAT proof, which drat-trim reports `s VERIFIED`;
  - two exhaustive verifiers;
  - `q12_factor.py`, which gives 15/14 and 432.
  These were not re-run; their outputs agree with the two new checks above.

## 2. Five agents, at most 18 bi-valued chores

Statement and proof sketch: [`FIVE_AGENT_EXTENSION.md`](five_agents_bivalued/FIVE_AGENT_EXTENSION.md).

**Statement.** Five agents, costs in a common pair {1, r}, at most 18 chores ⇒ an EFX allocation exists. So a five-agent counterexample needs at least 19 chores.

**The argument has three parts:**
- **Cited results.** He–Tao §5 for r ≤ 2, and Kobayashi–Mahara–Sakamoto (KMS) Thm 3.1 for m ≤ 10.
- **Census for m = 11–18.**
  - For 11–14 chores it is unrestricted: all 32 cheap-sets.
  - For 15–18 chores it covers only chores cheap for at most three agents.
  - Per interval of r, witnesses certify EFX at every real r ≥ 2.
- **Induction.** KMS Lemma 4.2 reinserts chores that are cheap for at least four agents.

**What is here:** the write-up, the all-domain coverage audit ([`logs/FINAL_COVERAGE.json`](five_agents_bivalued/logs/FINAL_COVERAGE.json)), the per-size manifests with SHA-256s, and the insertion-replay log.

**What is not here, and why:** the census data and the witness pools (gigabytes; for example `g2b18/` alone is 2.4 GB). The census took hours of compiled search, and I did **not** re-run any part of it. The checker sources live in the campaign tree and are not copied; the manifests pin their hashes. **Status: CHECKED-NUMERICALLY, AI-run, not independently reproduced.** The KMS insertion step uses a published lemma, which I did not re-derive.

## 3. Six and seven agents, two agent types

Write-up: [`original/G2D_RESULT.md`](two_type_census_n6_n7/original/G2D_RESULT.md) and [`original/g2d_method.md`](two_type_census_n6_n7/original/g2d_method.md).

**Statement.**
- n = 6 with m = 13–18, and n = 7 with m = 15–20.
- Agents split into two groups with identical cost rows (any split), and costs lie in {1, r}.
- Then for every real r ≥ 2 an EFX allocation exists.

Together with KMS (m ≤ 2n) and He–Tao (r ≤ 2), this covers two-type instances at these n up to m = 2n + 6.

**Re-checked 26 Nov.** [`check_coverage.py`](two_type_census_n6_n7/check_coverage.py) re-implements the continuous-coverage test from the written specification; it shares no code with `g2d_verify.py`. It does three things:
- computes, with exact fractions, the closed r-interval on which each saved witness is EFX;
- checks that every one of the 39,183 (cell, composition) cases is covered on [2, ∞);
- checks that every witness is a valid allocation.

**Result:** ALL PASS. 36 cells, 39,183 compositions, 74,520 witnesses, 0 uncovered, 0 unusable rows; 9 s. Output: [`check_coverage_output.json`](two_type_census_n6_n7/check_coverage_output.json). The witnesses themselves (2.3 MB) are in `original/g2d/*/witnesses.tsv`.

**Limit.** This re-check certifies coverage *given that the enumeration of compositions is the right finite domain*. The domain is all weak compositions of m into the four chore types, for each smaller-group size 1..⌊n/2⌋. Swapping the two groups is handled by the type symmetry. That reduction is argued in the write-up and was not formalised.

## 4. Where the EFX status of an allocation can change (active-boundary lemma)

Proof: [`active_boundary/CHAMBERS_REVIEW.md`](active_boundary/CHAMBERS_REVIEW.md).

**Statement.** n agents, m chores, costs {1, r}. If a fixed allocation's EFX status changes at an interior ratio r₀ = p/q > 2 (in lowest terms), then 1 + p + (n−1)q ≤ m, and this is sharp. This is what makes the census in sections 2–3 finite in r.

**Lean.** `EFXBoundary.active_boundary_chore_count` proves the integer counting step: a tight, nonconstant comparison at p/q forces the bound. Axioms: propext, Classical.choice, Quot.sound. It was rebuilt on 26 Nov in the staging Lean project. The reduction from "EFX status changes" to "a tight nonconstant comparison exists" is in the written proof, not in Lean.

**Sharpness check, re-run 26 Nov.** `chambers_review_witnesses.py` builds the sharpness examples for 3 ≤ n ≤ 7 and m ≤ 18 and evaluates each exactly at r₀ and on both sides of it. It reported 406 witnesses and 1,218 exact EFX checks, all as predicted. The output is identical to the original log.

## 5. Three agents, common three-value palette, at most 11 chores

Manuscript: [`three_agent_trivalued/manuscript/main.pdf`](three_agent_trivalued/manuscript/main.pdf), 20 pages, dated 27 Sep 2026; the source is beside it. The only changes are the byline and the AI sentence.

**Statement.** n = 3, m ≤ 11, and every c_i(g) ∈ {α, β, γ}, a palette common to all agents. Which level applies to which chore is personal to each agent, and the ratios are arbitrary. Then EFX exists.

**Status: CHECKED-NUMERICALLY, with uneven evidence. Read the tiers before citing:**

| Chores | Evidence | New? |
|---|---|---|
| m ≤ 6 | Prior work (KMS). | no |
| m = 7 | Exact sweep over 227 chambers, each DRAT-checked historically. The proofs were deleted; hashes remain and one proof was regenerated. | no: Zhang, [arXiv:2609.10585](https://arxiv.org/abs/2609.10585), covers 7–8 chores for arbitrary costs |
| m = 8 | Exact hash-audited sweep, not proof-producing. | no (Zhang) |
| **m = 9** | **Exact hash-audited sweep, not proof-producing.** | potentially |
| **m = 10, 11** | **Same, plus a learned menu of 4,248 allocations and three cited safe-complement theorems.** | potentially |

The potentially new window, m = 9–11, rests on the **weakest** tier. No retained, independently checkable certificate exists for m ≥ 8. I re-ran none of the sweeps.

On 26 Nov I checked arXiv only:
- Zhang's paper is at v2 (6 Oct 2026) and still stops at eight chores;
- a quick search found no three-agent, nine-chore result.
This is not a full novelty review. Zhang names m = 9 as the next case.

**Lean.** The `TriValCert` helper lemmas have no Lean theorem for the full statement:
- every EFX bundle is nonempty;
- coefficient ℓ₁ bounds m−1 and m−2;
- boundary closure;
- relabelling.
They were rebuilt here; see [`lean/STATEMENTS.md`](lean/STATEMENTS.md).

The manuscript's "Reproducibility" section points to paths in the campaign repository (`efx2/results/...`). Those files are not shipped here.

---

## Not done, and why

- **Section 2:** re-running the five-agent census (≈ 10^12 multisets) or shipping its data (gigabytes). Too large.
- **Section 5:** re-running the m = 7–11 sweeps. Hours of compiled search per tier, and the missing certificates would have to be regenerated first; that is weeks of work.
- **Section 1:** a Lean proof by symmetry reduction or by formalising the case argument. Unnecessary, since the brute-force kernel check is feasible.
- **Section 1:** counting the 432 optimal allocations in Lean. It would need a second pass over all allocations and an "if and only if" checker lemma; it is checked in Python only.
- **Section 5:** a bibliography refresh of the manuscript. The 9 Nov notes list gaps.

## Licences and AI use

Code (`*.py`, `*.lean`): MIT. Text and data: CC BY 4.0. See [`LICENSE`](LICENSE) and [`LICENSE-TEXT`](LICENSE-TEXT).

Some copied JSON logs had absolute local paths rewritten to relative `work/...` paths, so their bytes differ from the hashes recorded in the original campaign.

Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Fable 5.1, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol, gpt-6-astra) under the author's direction; not independently refereed. All reviews mentioned above are model reviews or same-campaign audits. Author: Maxwell Flanagan.
