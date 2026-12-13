# Erdős #23: two weighted Mycielski lifts

**Partial result.** If a triangle-free weighted base satisfies β≤W²/25, two equal-copy Mycielski lifts with arbitrary nonnegative apex weights satisfy β≤999 N²/25000. The sharp cutoff also survives independent ±0.01% final weight perturbations and edge deletions on the same vertices. A separate one-step cone covers the documented weighted 5-chromatic example and its ±0.1% final weight box. Neither result settles all weights on M5 or the unrestricted conjecture.

The [Lean formalization](lean/) verifies the finite weighted-graph two-lift bound and the robustness guarantee for ±0.01% weight perturbations and arbitrary edge deletions. It does not formalize the integer blow-up and chromatic-number corollaries, the heterogeneous one-step result, or the unrestricted conjecture.

`THEOREM.md` contains the proof and literature scope. `INDEPENDENT-REVIEW.md` checks the proof and arithmetic. The exact replays use Node.js with no dependencies:

```sh
sha256sum -c SHA256SUMS   # on macOS: shasum -a 256 -c SHA256SUMS
node verify-double.cjs
node verify-cone.cjs
```

The replays check the displayed bounds, not minimal cuts on the full class.
