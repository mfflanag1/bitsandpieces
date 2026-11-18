# An Adaptivity Speed Limit for Parallel AI Research

Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Fable 5.2, Claude Opus 5.5; OpenAI Codex: model not recorded) under the author's direction; not independently refereed.

**Corrections in this copy (26 Nov 2026).** Re-checking for this folder found three small errors in the 18 Nov draft. They are fixed in `paper/`; separately, the companion-paper paragraph was cut (see below):
- The printed heuristic constant for p = 0.8 was wrong: it is 1.0892, not 1.0900. For p = 1/2 it is 0.9386, not 0.9387.
- So the "matched to four digits at B = 10^5" claim was too strong. The real agreement is 3 to 4 digits at 10^5 and 4 to 5 digits at 10^6.
- Two growth-corollary statements claimed more than Theorem 1 supports. They are now weakened and labelled (see below).

## The result
There are B experiment slots per latency period, and designs for every contingent outcome may be pre-run speculatively. How fast a research line advances then depends on how the next design depends on past outcomes:

| Class (design depends on…) | Speed per period V(B) | Status |
|---|---|---|
| whole history (tree) | (ln B + ln H)/H + O(1) | published result (speculative execution and decoding, Tunstall codes); cited, and reproduced numerically here |
| counts of k+1 outcome classes | Θ(B^{2/(k+2)}) under non-caching policies (Theorem 1) | **PROVED** (model-checked; see below) |
| k = 1 sharp constant of the upper bound U(B) ~ (√3/2)(πpq)^{-1/3} B^{2/3} | | **HEURISTIC, CHECKED-NUMERICALLY** (constant of the upper bound, not of V) |
| finite state (m values) | ⌊B/m⌋ ≤ V ≤ B | PROVED (elementary) |
| caching in the count class | open | OPEN PROBLEM, stated in the paper |

Proposition 1 is the general sandwich behind all three:
- (i) the speed bound uses the current frontier state;
- (iv) caching policies can beat (i) in the finite class: U(2) = 3/2, yet the speed is ≥ 2 − 3/g. The exact value is computed here.

In a semi-endogenous growth model, the count class gives the parallelisation exponent λ = 2/(k+2).

Section 8 is a descriptive look at 10,000 Stockfish Fishtest runs: **EMPIRICAL-DESCRIPTIVE**. The speed exponent is not estimable from these data.

## What was checked, and how (26 Nov 2026)
**Theorem 1, my own hostile re-derivation (a model review, not a human check).** Every step holds as written:
- the Fourier bound |φ|² ≤ 1 − 4p₀p_*‖θ‖²/π², which uses 1 − cos u ≥ 2u²/π² on [−π, π];
- the Gaussian constant C_p = (2π)^{-k}(π³/(2p₀p_*))^{k/2};
- the choice N = ⌈B^{2/(k+2)}⌉ in Prop. 1(ii);
- in the lower bound, Kolmogorov's inequality with c = √(2k), the lattice count (3c)^k ∏σᵢ N^{k/2}, and Prop. 1(iii).

Earlier, on 13 Nov, Codex reconstructed Theorem 1 blind with different proofs: a direct Fourier bound, and a vector-martingale tube. That is two model families, and no human has checked it.

**k = 1 constant.** I re-derived the threshold heuristic. It is Gaussian window counting: B ≈ √(πpq)(2/3)^{3/2}N^{3/2}, and the captured mass is N·E[e^{−Z²}] = N/√3. It is a heuristic, not a proof. I also recomputed U(B) independently, using a top-B partition instead of a sort, out to B = 10^6:

| p | constant | U/B^{2/3} at B = 10^5 | at B = 10^6 |
|---|---|---|---|
| 1/2 | 0.93864 | 0.93887 | 0.93869 |
| 0.8 | 1.08920 | 1.08958 | 1.08928 |

**Growth corollaries (λ = 2/(k+2)), model review.**
- The exponent, the singularity conditions and the long-run growth rate lim t⁻¹ ln A = 2n/((k+2)β) all hold.
- **Weakened 1:** "g_A → 2n/((k+2)β)" needs V(B)/B^{2/(k+2)} to converge, which Theorem 1 does not show. Without it, g_A is only within a constant factor of that value.
- **Weakened 2:** the prefactor (det Σ)^{-1/(k+2)} comes from a heuristic.
- **Tree class, Cor. 3(b).** The strict cases of min(σ, η_H) + η_τ ≷ β are now proved from crude uniform bounds on V, which the paper states. The old claim that "at equality the log factor does not suffice" is relabelled heuristic.
- All count-class corollaries keep the non-caching restriction.

**Re-runs on copies, Python 3.10, numpy 2.2, scipy 1.15, scikit-learn 1.7:**
- `code/check_mergeable_gate1.py`: output identical to the archived one.
- `code/check_tunstall_gate0.py` and `code/check_caching_gate1.py`: outputs reproduce.
- Two small fixes in the text. The table now reads 76–89% (was 76–88%), and the Tunstall error at (0.5, 0.3, 0.2) is 0.00015 (was printed as 0.0001).
- `fishtest/analyze.py` on the cached pages: `results.json` is byte-identical to the archived one. After the redaction below, only the 8 author labels differ.
- `fishtest/speed_envelope.py 0.107` and `0.14`: match the paper.
- `code/independent_checks.py` (new) computes Prop. 1(iv) exactly in rational arithmetic. Speed is 19/12 at g = 3, 1.80625 at g = 10 and 1.998 at g = 1000. It is ≥ 2 − 3/g everywhere, and it beats U(2) = 3/2 from g = 3 on. It matches the simulation.

**Companion paper removed (Max's decision, 26 Nov 2026).** The paragraph "Mapping into the companion Speed Limits model" (in Section 6, Growth corollaries) and the bibliography entry for the unpublished companion paper "Speed Limits on AI Takeoff" are cut. Nothing else in the paper cited it, and no result depends on it. The PDF was rebuilt (still 16 pages; the LaTeX log has no undefined references or citations).

## Reproduce
```
cd code
python3 -I -B check_mergeable_gate1.py   # Table 2, ~10 s
python3 -I -B check_tunstall_gate0.py    # tree class vs Drmota-Reznik-Szpankowski
python3 -I -B check_caching_gate1.py     # Prop. 1(iv) and Remark 1 simulations
python3 -I -B independent_checks.py      # U(B) to 1e6; exact Prop. 1(iv), ~3 s
cd ../fishtest
python3 fetch.py 200                     # fetches the CURRENT newest 200 pages into raw/
python3 -I -B analyze.py                 # writes results.json
python3 -I -B speed_envelope.py 0.107
```
The Fishtest API serves the newest runs first, so a new fetch gets a different window and different numbers:
- `run_ids.txt` lists the 10,000 run IDs analysed;
- `SHA256SUMS_raw_pages.txt` holds the hashes of the 200 page bodies retrieved on 14 Nov 2026.

## Contents
- `paper/paper.tex`, `paper/paper.pdf`: the 16-page paper, a lightly fixed copy of the 18 Nov draft.
- `code/`: the numerical checks.
- `outputs/`: their outputs from today's runs.
- `fishtest/`: the fetch script, the analysis and envelope scripts, derived `results.json`, run IDs and page checksums.

## Not included, and why
- **The 200 raw Fishtest API pages (3.3 MB).** Fishtest states no data licence, and the pages contain author handles and free text. The same goes for the hand spot-check file of reconstructed lines (`analyze.py` now writes it under the git-ignored `raw/`). In `results.json`, the author handles in `top_authors_max_concurrent` are replaced by rank labels.
- **The 66-page partial pilot output, and the internal lane notes** (ledger, gate reports, prompts). These are process records, not results.
- **Lean.** No Lean project was assigned to this item. The finite core of Prop. 1(iv) is the one-line U(2) = 3/2. The real content is an infinite-horizon argument about a stochastic policy, which is not a quick formalisation. The exact rational computation in `independent_checks.py` stands in for it.
- **A human proof check, and an exhaustive folklore search.** The count-class law is elementary, so folklore risk remains. Earlier searches came back negative, at about 70% confidence.

Licences: code MIT; text and derived data CC BY 4.0 (see `LICENSE`).
