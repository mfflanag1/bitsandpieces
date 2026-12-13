# Zelinsky’s small-component conjecture: at most six distinct primes

For every primitive non-deficient integer (n>1) with at most six distinct prime divisors, at least one exact prime-power divisor (p^a) satisfies `p^(a+1) < 2 rad(n)`. This is the strict inequality in [Conjecture 1](https://arxiv.org/html/2005.12115v5) of Joshua Zelinsky’s paper. The new scope is odd integers with five or six distinct prime factors, without a cutoff on their value or exponents. Earlier cases come from Lemmas 3–4 and Proposition 6. The unrestricted conjecture remains open in this work.

## Replay

Requires Node.js and Python 3; no package installs or network.

```sh
shasum -a 256 -c SHA256SUMS
node replay.cjs
python3 replay-relaxed.py
```

The first traverses 117 and 14,863 prefixes for k=5 and 6. The relaxed Python replay uses only the elementary initial prime bound, tests each odd candidate up to the Euler bound, and omits gcd and greedy suffix pruning; it traverses 130 and 18,346 prefixes. Both find zero supports at k=5 and the same sole k=6 support. At that support the exact component-power thresholds violate the necessary inequality for primitivity, ruling out all exponent vectors.

Read `PROOF.md` for the exhaustion argument and the first unresolved case. `INDEPENDENT-AUDIT.md` records the separate verification.
