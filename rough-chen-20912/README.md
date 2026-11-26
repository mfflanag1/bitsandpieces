# A fixed-centre rough Chen theorem with exponent 0.20912

Maxwell Flanagan, November 2026.

## Statement

Let g = 0.20912, I = [N/2, 3N/4], and H(N) = |I| 𝔖(N) / log²N with |I| = N/4 and 𝔖(N) = 2C_N the Goldbach singular series. Let

C_g(N) = #{ p ∈ I prime : N − p is prime, or N − p = p₁p₂ with primes p₁, p₂ > N^g }.

**Theorem.** For every c < 1.0126·10⁻⁴ and every sufficiently large even N,

C_g(N) ≥ c · H(N) = c · 𝔖(N) · (N/4) / log²N.

Note the factor N/4 (the length of the shell): in terms of 𝔖(N)N/log²N the constant is c/4. The result is ineffective (no N₀ is computed). In particular, at a large even N with no Goldbach representation, every counted N − p is a product of two primes both larger than N^0.20912.

**Method.** Wu's form of Chen's double sieve (Acta Arith. 114, 2004), localised to the shell p ∈ [N/2, 3N/4], with the three- and four-prime products switched and priced at the levels allowed by Maynard's Type II estimate near x^{1/2} (*Primes in arithmetic progressions to large moduli III*, arXiv:2006.08250, Proposition 5.3), applied at the residue N through its nested suprema. Every remainder input has the maximum over residues inside the sum over moduli. Wu's fixed-residue Lemmas 2.5–2.9 and Lichtman's results are not used. A non-rigorous float model of the same chain at level 1/2 only is negative for every sampled g ∈ [0.17, 0.205], so the result depends on Maynard's Proposition 5.3.

**Context.** The largest exponent for this Goldbach-centre problem that we found in print is 1/8 (Richert's TIFR lectures, Thm 13.1; Nathanson, GTM 164; Tao's 254A notes). The only claim above 1/8 we found is an unrefereed preprint using a different, Lichtman-dependent input. The search was done by AI systems and is incomplete; the paper's introduction lists what was searched and what could not be accessed. We claim nothing beyond "not found in the sources checked".

## Status

| Category | Item | Evidence |
|---|---|---|
| Lean-certified | none | There is no Lean component. |
| Written proof only | The Theorem above | `paper/rough_chen_20912.pdf`. Reviewed by AI systems only: an outline-level check of the whole chain and its inputs, then a fresh-context referee reading of the written proof (verdict **SOUND WITH FIXABLE GAPS**, no fatal step), then an adversarial review of Lemma M and its uses (verdict **HOLDS WITH FIXES**, all minor). The requested fixes are applied, apart from one cosmetic tightening (see `VERIFICATION.md`). Not human-refereed. |
| Written proof only (numerics) | The constant enclosure [1.0126·10⁻⁴, 1.0899·10⁻⁴] and the shell constants h₃ = 0.007561690123, H₂ = 0.019442025575 | Directed computations in `checks/` (Arb ball arithmetic for one-dimensional terms; IEEE-double monotone cell bounds with a 1 ± 10⁻⁹ safety factor for the rank-4 and cube-sum terms; exact rationals for level slacks). Replayed in staging with identical output. |
| Black-box inputs (cited, not re-proved) | Wu 2004 Lemmas 2.2 (Rosser–Iwaniec linear sieve, well-factorable weights), 2.3 (Pan–Ding residue-uniform Bombieri–Vinogradov), 2.10 (Buchstab ω bounds); Bombieri–Friedlander–Iwaniec 1986 Theorem 0(b); Maynard III Proposition 5.3; PNT with classical error; Mertens | Hypotheses checked against the sources by AI systems. |
| Conditional / not proved | Larger exponents (e.g. 0.20913) and the larger shell constants from the run with the optional "one-strip" seed term | Not claimed here; that term is not part of the paper's Lemma 3.1. |

The step a specialist should check first is the weight factorisation in Lemma M(b), the only place a level above 1/2 enters.

## How to verify

Paper (TeX Live, `latexmk`):

    cd paper && latexmk -pdf rough_chen_20912.tex

Numerics (Python 3.10 with `checks/requirements.txt`; about 2 minutes in total on a laptop):

    cd checks
    python3 -I -B margins.py
    python3 -I -B rigorous_final.py 0.20912 --n 1200 1200 600 --bins 20000 --median
    python3 -I -B rigorous_recursion.py --M 100 --n 200 --group 1 --archived-seeds --omega-const 0.56715 --no-p3

Expected: `FINAL coefficient enclosure [lo, hi] = [1.0125735650e-04, 1.0899379275e-04]`, and `H(2)=0.019538934591 ... h(3)=0.007592181284` (both above the values used). Further commands and recorded outputs are in `VERIFICATION.md` and `checks/README.md`.

## Provenance

The proof, the checkers and this folder were produced in November 2026 from internal working notes: a written proof (26 Nov 2026), a referee report on it (26 Nov 2026), an independent outline-level check with its own numerics (25 Nov 2026), and an earlier audit of the archived constants (23 Nov 2026). Only the paper, the checkers and their outputs are shipped.

## AI disclosure

Produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which drafted the proof, the paper and the checkers. All review to date is by AI systems; no human specialist has refereed this work. There is no Lean formalisation; the written proof is not machine-checked.

## Licence

Code: MIT. Text and figures: CC BY 4.0. See `LICENSE`.
