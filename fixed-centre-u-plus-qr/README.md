# A fixed-centre representation N = u + qr with two prescribed prime factors

Maxwell Flanagan, November 2026.

## Statement

Let 𝔖(N) = 2∏_{p>2}(1 − (p−1)⁻²)∏_{p|N, p>2}(p−1)/(p−2) be the binary Goldbach singular series, with the factor 2 at the prime 2.

**Theorem.** For every sufficiently large even N there are at least

10⁻³ · 𝔖(N) · N / (log N)³

distinct integers u with N = u + qr, where q and r are primes with

(5/4)N^{1/3} ≤ q ≤ (3/2)N^{1/3},  (2/5)N^{2/3} ≤ r ≤ (1/2)N^{2/3},

and N/4 ≤ u ≤ N/2, u is a prime or a product of two distinct primes, and every prime factor of u exceeds N^{41/1000}. All primes in each representation are distinct.

The proof gives the constant 10948380627/10¹³ = 0.00109483… before the o(1). The result is asymptotic and ineffective: the Siegel–Walfisz input has ineffective constants, and no N₀ is computed. The theorem does **not** assert that any u is prime. Every u it supplies at a given N may be a semiprime.

**Corollaries (same paper).** (i) Widening to N^{1/3} < q < 2N^{67/200} gives ≫ 𝔖(N)N/(log N)² distinct such u. (ii) One can choose ≫ 𝔖(N)N^{41/1000}/log N of these representations that are pairwise prime-disjoint.

**Method.** The proof is a weighted linear sieve on u = N − qr with sifting limit N^{1/25}. The weight subtracts one of 132 frozen rational coefficients for each set of at most four prime factors of u lying in prescribed logarithmic bins. The level of distribution N^{1/2}/(log N)^B for the product qr, at the fixed residue N, comes from Bombieri–Friedlander–Iwaniec (Acta Math. 156, 1986), Theorem 0(b). The positive weight on u with three or more prime factors is bounded above by switching: for fixed q and fixed factor boxes of u, impose u ≡ N (mod q) and sieve (N − u)/q from above, again via Theorem 0(b), with the full modulus qd. Exact integer computations certify the two limiting constants: the direct coefficient is K₀ ≥ 0.169436740306, and the loss integral is I ≤ 0.079151623. The cost of raising the least prime factor from N^{1/25} to N^{41/1000} is 3341/384000. The margin that remains is positive.

**Excluded.** A separate "896/249 addendum" relies on a moving-residue distribution input of Lichtman. It is **not** part of this folder and is not claimed here.

## Status

| Category | Item | Evidence |
|---|---|---|
| Lean-certified | none | There is no Lean component. |
| Written proof only | Theorem; Corollaries (i), (ii) | `paper/fixed_centre_u_plus_qr.pdf`. Reviewed by AI systems only. An earlier internal review by Codex readers produced the private campaign note. In staging, a Claude referee read the written proof line by line. Verdict: **SOUND**. There are no fatal or serious issues. Nine minor issues were found, and all are resolved in the paper (`VERIFICATION.md`). Not human-refereed. |
| Exact finite certificates | K₀ ∈ [0.169436740306, 0.175340168998]; I ≤ 0.079151623; final coefficient 10948380627/10¹³ | `checks/frozen/` contains the three original integer and rational verifiers, which use only the Python standard library. They were replayed in staging with the recorded outputs. An independent interval-arithmetic engine in `checks/independent/` (mpmath) lands inside both enclosures. |
| Black-box inputs (cited, not re-proved) | BFI 1986 Theorem 0(b); the Rosser–Iwaniec / Jurkat–Richert linear sieve; Siegel–Walfisz; PNT; Mertens | Hypotheses (A1), (A2), the residue N, and the max-inside-the-sum form were checked against the BFI text by an AI reader. |
| Conditional / not proved | u prime at every large even N (blocked by parity in this scheme; see paper, Remark on parity); a numerical N₀; optimality of the weights; the 896/249 addendum | Not claimed. |

**Novelty.** The statement was not found in the sources checked: Chen (1973) and Wu's double-sieve papers; Togashi–Uchiyama (1964), which treats two summands with at most three prime factors each; and Matomäki–Zuniga Alterman, *Weighted sieves with switching* (2025). These statements do not prescribe these size boxes. No exhaustive priority search has been done, and a simpler choice of weights might give the same result. An unrefereed 2025 preprint claims an unrestricted sum of two exact semiprimes. It was not used.

## How to verify

Paper (TeX Live):

    cd paper && latexmk -pdf fixed_centre_u_plus_qr.tex

Frozen certificate (Python ≥ 3.9, standard library only; under 10 s in total):

    cd checks
    python3 -I -B frozen/direct_check.py        # Direct numerator bounds 169436740306 175340168998 denominator 10^12
    python3 -I -B frozen/loss_check.py          # Certified switched loss <= 79151623/1000000000
    python3 -I -B frozen/consequences_check.py  # ... final count coefficient 10948380627/10000000000000

Independent engine (needs `mpmath`, see `checks/independent/requirements.txt`; about 1 to 3 minutes per run; the self-test takes 11 to 35 minutes, and the staging replay printed `ALL SELF-TESTS PASSED`):

    python3 -I -B independent/m2_k0.py   frozen/weights.txt out/m2_k0.json
    python3 -I -B independent/m2_loss.py frozen/weights.txt out/m2_loss.json         # default tolerance 1e-9
    python3 -I -B independent/m2_loss.py frozen/weights.txt out/m2_loss_tol12.json 12
    python3 -I -B independent/m2_selftest_breakpoints.py frozen/weights.txt

The recorded outputs are in `checks/out/`. Exact commands and hashes are in `VERIFICATION.md`.

## Provenance

The proof, the weight table and the three frozen verifiers were produced on 17 November 2026 in a private campaign. They were frozen in a certificate archive with SHA-256 `0b820c95baf077ce96a9e3ea3786f8317d3cb541d6df2fbe36dbd1f488bf0c5f`. The archive's `SHA256SUMS` matches the four files shipped in `checks/frozen/` byte for byte. The independent engine was written on 25 November 2026 from the written definitions, without the archived code. Two of its files were edited in staging, and only to replace local absolute paths. The paper was written in staging on 26 November 2026 from the campaign notes. Only the paper, the checkers and their outputs are shipped.

## AI disclosure

This work was produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which drafted the proofs, the weight table and the checkers. All review to date is by AI systems; no human specialist has refereed this work. There is no Lean component; the written proof is not machine-checked. The finite certificates are exact computations whose code is included.

## Licence

Code is under the MIT licence. Text is under CC BY 4.0. See `LICENSE`.
