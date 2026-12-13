# Layered divisor density: exact finite-window bridge in Lean

Private formalization of the discrete and finite-window argument in
*Natural densities for layered divisor partitions and signed-perfect numbers*.
The prior exact separator sources are byte-identical and its separate ZIP is
unchanged. Earlier k-layer definitions and coprime inheritance are credited
to [Mahanta, Saikia and Yaqubi](https://arxiv.org/abs/2008.11096) and
[Peng–Bhaskara Rao](https://arxiv.org/abs/0912.0052); the question concerning
signed-perfect density is in [Ross, Conjecture 16](https://cs.uwaterloo.ca/journals/JIS/VOL27/Ross/ross3.pdf).

**This is a conditional density theorem, not a formal proof of the analytic
premise.** The central hypothesis `AnalyticWindows` says that for each
ε>0 there exists one finite window whose actual exceptional cutoff fraction
is <ε for all sufficiently large positive cutoffs X. No Mertens theorem,
probabilistic good-window existence, prime-tail Markov estimate, or analytic
instantiation is proved in this archive. It does not formalize the
signed-perfect identification.

## Checked proof content

- `exact_separator_rational` is the prior discrete theorem: if m>0, q>1,
  k≥2, gcd(m,q)=1, and σ(m)(σ(q)/q−1)<1, m is layered iff mq is layered iff
  mq has a partition separating endpoint divisors 1 and mq.
- `prime_part_split` verifies that the primes in a finite set S determine
  an exact prime part m and coprime complementary part q with mq=n.
  `primeFiber_iff_primePart` and `primeFiber_periodic` verify that a fixed
  positive smooth part is represented by finitely many exact prime-power
  divisibility/nondivisibility requirements. `primeGap_periodic` verifies
  the finite prime-gap exclusion predicate is periodic.
- A `Window` has finitely many indices, each with a finite prime set for
  the smooth part, a finite prime gap set, and a numerical bound. Its
  actual periodic approximant is the union of the predicates “has the
  specified gap and a bounded layered smooth part.” The exception is the
  bounded initial segment covering q=1, or no gap, or some gap with a
  smooth part above its bound, or some gap with a bounded smooth part
  whose separator inequality fails. Both cutoff sandwich inclusions are
  checked for the actual layered and endpoint-separated predicates.
- `Window.exception_cutoff_le` bounds the exception's actual cutoff
  fraction by max(B_j)/X, plus the no-gap cutoff fraction, plus the sum
  of the individual big-part and thick-tail cutoff fractions.
  The right side is not estimated here.
- `periodic_density` proves the asymptotic density of a genuine periodic
  predicate on positive integers, and `layered_density_if_analytic_windows`
  assembles the shared natural density and the zero difference density
  **conditional on AnalyticWindows**. The same conditional conclusion
  holds after intersection with any fixed periodic predicate, with the
  fraction still measured among all positive integers.

## Replay

Pin Lean 4.32.2 and Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Run `./replay.sh`; in a fresh networked workspace compiled dependencies
can be fetched via `lake exe cache get`. Recorded replay freshly compiled
all six local modules from extraction reusing only pinned third-party
dependencies, then independently kernel-replayed every local module.
