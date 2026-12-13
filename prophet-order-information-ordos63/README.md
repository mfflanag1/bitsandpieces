# ORdős #63: prophet order information

[Problem 63](https://ordos-problems.github.io/problems/random-order-vs-worst-case-known-order.html) asks about a single choice from a known product distribution under an unknown uniformly random order, against the worst fixed order announced in advance. The answer depends on what is revealed at arrival:

- **Label revealed:** yes, uniformly random unknown order is never worse; the same threshold policy works even under adversarial order if the adversary has not seen unrevealed values.
- **Label hidden:** no. Two independent values give (15/8) under unknown uniform order and (2) in either announced order.

The exact detail page confirms the single-choice scope but does not explicitly specify label disclosure. The extra four-item rank-two example separates unknown **oblivious adversarial** order from worst announced order ((189/16 < 95/8)); its unknown uniform payoff is (293/24), so it does not give a uniform rank-two counterexample.

    sha256sum -c SHA256SUMS
    node replay.cjs

The proof is analytic. The replay independently enumerates all 24 announced orders for the rank-two example, and computes the two suffix vectors and uniform value by Bellman recursions. Root-level mathematical review separately confirmed the proofs and example arithmetic.
