# Lean formalization: dyadic sign classification

One Lake project, Lean and Mathlib v4.32.1 (`lean-toolchain`, `lake-manifest.json`), with two libraries in the namespace `DyadicSign`:

- `GoldbachFormal`: 62 modules. The qualitative classification, the formal proof of Vinogradov's theorem for primes, the Pell seed construction, and the finite forcing certificate for Theorem 1.6.
- `GoldbachReview`: 5 modules. Corollaries of `GoldbachFormal`: qualitative Theorems 1.2 and 1.3, the hostile half of Corollary 1.4, interval equidistribution over primes ℓ ≡ 1 (mod 4), and a logarithmic rate for Theorem 1.2.

Theorem numbers refer to the manuscript in `../paper/`. Some module docstrings in `GoldbachReview/` use an older numbering in which the manuscript's Theorems 1.2, 1.3 and Corollary 1.4 are called Theorem 1.1, Theorem 1.2 and Corollary 1.3.

## Verify

From this directory, with `elan` installed:

```sh
lake exe cache get && lake build && lake env lean Audit.lean
```

`Audit.lean` prints the headline statements and runs `#print axioms` on 86 declarations. Each must depend only on `propext`, `Classical.choice` and `Quot.sound` (or a subset of them). The sources contain no `sorry`, `admit`, `axiom` or `native_decide`. Finite checks are done by kernel reduction (`decide`).

`shasum -a 256 -c SHA256SUMS` checks the files in this directory.

## Headline declarations

| Declaration | Statement |
|---|---|
| `PrimeRotation.primeCancellation` | For irrational α, the mean of e(αp) over primes p < N tends to 0. This is Vinogradov's theorem (1940) in qualitative form. The proof here is new Lean code, but the theorem is classical. |
| `PrimeRotation.classification` | For a sign `h` on the odd integers, the set of k ≥ 3 at which `h` is admissible at 2^k fails to have natural density zero iff `h` is 1 or χ₈ on the odd integers. |
| `Review.classification_unfolded` | The same statement with "positive upper density" written as a `limsup` and all project definitions unfolded. |
| `Review.hostile_classification` | The hostile version: χ₋₄ and χ₋₈. |
| `Review.badRelation_density_zero` | For each prime p ≥ 11, the exponents at which some admissible sign has h(p) ≠ h(p − 8) have natural density zero (qualitative Theorem 1.2). |
| `Review.badCutoff_density_zero` | For each P, the exponents at which some admissible sign disagrees with its model at some odd n ≤ P have natural density zero (qualitative Theorem 1.3). |
| `Review.badRelation_rate` | For each prime p ≥ 11 there are c > 0 and C with #{k < K : bad} ≤ C·K·(log K)^(−c) for K ≥ 3. The exponent c is the non-explicit Lean seed share. It is not the manuscript's σ_p. |
| `Review.primeIntervalDistribution` | For irrational θ, the primes ℓ ≡ 1 (mod 4) with {θℓ + β} ∈ [a, b) have relative share (b − a)/2 (Lemma 5.2 for a = 1). |
| `forced_range`, `forcing_and_density`, `density_decimal` | Theorem 1.6: every odd prime q ≤ 83 is forced at 2^k for 8 ≤ k ≤ 2050, and more generally when k − 2 has a divisor in [6, 2048]; the density of such k, with an eight-digit enclosure 0.83228196 < D < 0.83228197. |

## What the Lean seeds are

`PrimeRotation.pellSeedShare` proves that the Pell seeds have a positive lower share among the primes. The Lean seeds differ from the manuscript's seed set:

- only indices ℓ ≡ 1 (mod 4) are used;
- the unit is a Pell solution of discriminant (2u)²D, not ε^H;
- the positivity window is obtained by continuity, not as artanh √(d/b).

So the share constant is some positive number, not σ_p or κ_p. The rate exponent in `badRelation_rate` is this constant.

## Provenance and attribution

- The modules in `GoldbachFormal/Dyadic/Cancellation/` (the proof of `primeCancellation`, through Selberg's identity, a Selberg-sieve Brun–Titchmarsh bound and a bilinear estimate) and `GoldbachReview/` were written for this project and do not port any upstream proof.
- `GoldbachFormal/Dyadic/PNT/` (the prime number theorem in arithmetic progressions) is adapted from the PrimeNumberTheoremAnd project and from Mathlib's `NumberTheory/Chebyshev.lean`. Both are under Apache-2.0. See `GoldbachFormal/Dyadic/PNT/NOTICE.md` and `GoldbachFormal/Dyadic/PNT/LICENSE`; the file headers keep their copyright notices.
- `GoldbachFormal/Dyadic/Certs/` is generated certificate data: 312 certificates in `C00`–`C15` and the small exponents k₀ = 4, …, 7 in `Small.lean`. Each chunk is checked by `decide +kernel`, and `Cert.sound` turns a checked certificate into the forcing statement, so the generator (not included) need not be trusted.
