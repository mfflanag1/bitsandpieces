# Truncated Möbius divisor sums on prime reflections at a fixed even centre

Author: Maxwell Flanagan

Let N be a large even integer, p < N a prime, t = N − p, and M_u(t) = Σ_{d | t, d ≤ u} μ(d). Put L = log N, 𝔐 = N𝔖(N) with 𝔖 the binary Goldbach singular series, and δ = 1 − (1 + log log 2)/log 2 = 0.08607…, the exponent of Erdős, Tenenbaum and Ford.

## Results

Numbers refer to `paper/signed_mobius_reflections.pdf`.

- **Theorem 1.1 (absolute first moment at a fixed centre).** Uniformly at every sufficiently large even N and for N^0.3 ≤ u ≤ N^0.51, Σ_{p<N} log p |M_u(N − p)| ≪ 𝔐 L^(−δ) (log L)^(2δ). The same holds, with an extra factor 1/φ(s), for the sums Σ_{e | t, (e,s)=1, E₁<e≤E₂} μ(e) over reflections divisible by a prime s ≤ N^(1/12).
- **Corollary 1.2 (marked shell).** For prime s | t, Σ_{e | t, (e,s)=1, Q/s<e≤Q} μ(e) = M_Q(t). So the marked sum R(N) = ½ Σ_p log p log t Σ_{s ≤ N^(1/12), s | t} (…) equals ½ Σ_p log p log t ω_Y(t) M_Q(t), and its absolute version is ≪ 𝔐 L^(1−δ) (log L)^(1+2δ).
- **Theorem 1.3 (sharpness, dyadic).** At u = ⌊√N/(log N)^C⌋, both the positive and the negative parts of M_u(N − p), summed with weight log p over p < N and over even N in [X, 2X], are ≫ X² L^(−δ) (log L)^(−3/2). So δ is optimal for row-by-row absolute bounds, up to powers of log L.
- **Theorem 1.4 (radical cutoff).** With K(t) = Σ_{d | rad t, d ≤ √rad t} μ(d) log(√rad t / d), Σ_{p<N} log p K(N − p) = 𝔐 + O(𝔐 L^(−δ) (log L)^(1+2δ)) uniformly in even N.
- **Lemma 1.5 and Corollary 1.6.** K(t) = 0 whenever ω(t) is odd and at least 3. Order two gives log of the smaller prime, order four is never positive, and K(t) = 0 whenever the largest prime exceeds the product of the others. Hence G(N)/2 = 𝔐 − E_even(N) + o(𝔐), where G is the ordered log-weighted Goldbach count and E_even sums log p K(N − p) over composite reflections with an even number of distinct prime factors.
- **Theorem 1.7 (exponential tail).** Σ_{p<N, ω(N−p) ≥ k} log p |K(N − p)| ≪ 1.005^(−k) 𝔐, uniformly in k and even N.
- **Proposition 1.8 (fractional moments; a corollary of Granville–Koukoulopoulos–Maynard).** For fixed 0 < β ≤ β* = 2 log(1/log 2)/log 2 = 1.0575…, Σ_{P⁺(n) ≤ Y} |M_Y(n)|^β / n = (log Y)^(1−δ+o(1)), with lower bound (log Y)^(1−δ)(log log Y)^(−3/2).

None of these results shows that any even number is a sum of two primes. Corollary 1.6 is an identity. Using it for Goldbach would need a uniform bound E_even(N) ≤ (1 − ε)𝔐, which is not proved here.

## Status

There is no Lean formalization for this folder.

| Category | Statement | Where |
|---|---|---|
| Lean-certified | none | — |
| Written proof only | Theorem 1.1, Corollary 1.2 | paper §3 |
| Written proof only | Theorem 1.3 (dyadic lower bound for each sign; uses GKM (1.4)) | paper §4 |
| Written proof only | Theorem 1.4, Lemma 1.5, Corollary 1.6 | paper §5 |
| Written proof only | Theorem 1.7 (constants very large, not numerically useful for small k) | paper §6 |
| Written proof only, direct corollary of published work | Proposition 1.8: a short Hölder argument from GKM (1.4) and GKM Theorem 10.1(b). Remark-level. | paper §7 |
| Conditional / not proved | Any lower bound for a signed sum at an individual centre; any bound E_even ≤ (1 − ε)𝔐; any explicit N₀; the exponent for β > β*; optimal powers of log log | paper §9 |
| Not included | A weaker rough-reflection variant (exponent δ/2) from the source records. It is mentioned in a remark without proof. | paper Remark 1.10 |

Exact and finite checks of the algebraic identities are in `checks/` (see below). They test finite instances only.

## What is new and what is not

- The exponent δ is Ford's, and the integer support estimate for M_R is Granville–Koukoulopoulos–Maynard (GKM), equation (1.4). Proposition 1.8 follows directly from GKM and is included only because it explains the exponent. We did not find it stated in the sources below.
- The ingredients of Theorems 1.1–1.7 are standard: upper-bound sieves, Bombieri–Vinogradov, the Goldston–Yıldırım evaluation, a Plancherel computation, and GKM (1.4). We have not found three things in the sources checked: the uniformity at every fixed even centre over prime reflections, the transfer of the cutoff to √rad(N − p) with the resulting vanishing on odd orders, and the exponential tail. A specialist may regard Theorems 1.1 and 1.3 as routine once the question is posed.
- Sources checked: Granville–Koukoulopoulos–Maynard, arXiv:1606.06781 (statements read directly for this folder); Ford, Ann. of Math. 168 (2008); Erdős–Hall, J. Reine Angew. Math. 315 (1980); Dress–Iwaniec–Tenenbaum, J. Reine Angew. Math. 340 (1983); de la Bretèche–Dress–Tenenbaum, arXiv:1902.09956; Koukoulopoulos, arXiv:0905.0163; keyword searches in English and French. Hall–Tenenbaum's *Divisors* was only partly accessible. The source records also mention Indlekofer–Timofeev on truncated divisor sums over shifted primes; that paper was not re-checked for this folder. No priority claim is made.

## Contents

- `paper/`: `signed_mobius_reflections.tex` and the compiled `signed_mobius_reflections.pdf` (14 pages).
- `checks/`: Python checkers (standard library only) and their outputs in `checks/outputs/`. `requirements.txt` records the Python version.
- `VERIFICATION.md`: referee report (verdicts and numbered issues), what was replayed, commands, outputs and hashes.
- `LICENSE`, `SHA256SUMS`.

## How to verify

Checkers (Python 3.9 or later, standard library only; each runs in under 15 seconds):

```sh
cd checks
python3 -I -B check_identities.py
python3 -I -B check_radical.py
python3 -I -B shell_identities.py
python3 -I -B exponents.py
python3 -I -B optimal_check.py
python3 -I -B illustrate.py
```

Paper:

```sh
cd paper
latexmk -pdf signed_mobius_reflections.tex
```

File integrity: `shasum -a 256 -c SHA256SUMS` from this folder.

## Provenance

The results were developed in four internal research campaigns (November 2026): a signed-shell campaign (Theorems 1.1, 1.3, 1.4, Lemma 1.5), a radical-even campaign (Theorem 1.7), a mixed two-large-prime campaign (Proposition 1.8) and a fixed-centre compensation campaign (the variant in Remark 1.10). The manuscript in `paper/` was written for this folder from those records. Its proofs were reorganized and several gaps were repaired; see `VERIFICATION.md`. `check_identities.py` and `check_radical.py` are verbatim copies from the source records. `optimal_check.py` is a copy with one import replaced by the inlined helper it imported. `shell_identities.py`, `exponents.py` and `illustrate.py` were written for this folder.

## AI disclosure

Produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which drafted the proofs and checkers. All review to date is by AI systems; no human specialist has refereed this work. There is no Lean formalization, and the written proofs are not machine-checked.
