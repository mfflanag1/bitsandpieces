# Tight quadratic priority-neutrality testing

From raw strict one-to-one rankings, decide whether a candidate matching is priority-neutral in O(n²) time and space, n bounding the number of agents. This includes incomplete applicant lists and unmatched participants. A matching Ω(n²) lower bound holds for sequential probes to explicit priority rank words, even with the candidate and all applicant preferences public, deterministically and for bounded-error randomization. No many-to-one, ties, dynamic preprocessing, or parallel/communication lower bound is asserted.

The upper proof addresses Thomas's runtime question by composing Faenza–Zhang's legal-rotation preprocessing (inverting their student rotations), Thomas's suggested school-node movement compression, and a single strongly connected components pass over the active graph. The sources are credited for their components.

```sh
sha256sum -c SHA256SUMS
node replay.cjs
```

This exact replay uses five designed fixtures with known legal rotations, checks the downstream decision on 48 candidates (35 accepted), and verifies 44 priority transpositions for the lower-bound construction. It does not implement or benchmark Faenza–Zhang's preprocessing.
