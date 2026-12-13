# Erdős #23: Lean check of the equal-copy weighted Mycielski two-lift theorem

This is a Lean formalization of the main partial theorem in [Bits and Pieces](https://github.com/mfflanag1/bitsandpieces/blob/dc201a466998b4fb00bc8cf49ac89bf5f95b5fdf/erdos-23-weighted-mycielski-lifts/THEOREM.md), not a solution of unrestricted Erdős #23 or a priority claim. The earlier exact Node replays are not proof inputs.

## Scope

- `WeightedMycielski.triangleFree_double_beta`: for any finite triangle-free symmetric graph, arbitrary nonnegative real base vertex weights with positive mass W, and arbitrary nonnegative apex weights u and r, a sharp base optimum β≤W²/25 implies after two equal-copy lifts β≤(999/25000)N², where N is the actual final vertex weight mass.
- `WeightedMycielski.robust_triangleFree_double_beta`: for the same lifts, whenever every final vertex weight is independently varied by at most ±1/10000 relative to its own value and edges are removed arbitrarily on the same vertices, the minimum monochromatic-edge weight still satisfies β≤N'²/25. Zero weights stay zero.
- The model uses finite Boolean adjacency and two-colors, undirected edge weight w(i)w(j), exact diagonal-free graph costs (symmetric ordered pair sum divided by 2), and explicitly minimizes over all two-colorings. Weighted Mantel is proved using weighted degrees, disjoint neighborhoods, and Cauchy–Schwarz. Arbitrary numbers of vertices and unbounded nonnegative real weights are included. The lift is triangle-free and symmetric whenever its base is.
- Not formalized here: the integer blow-up and chromatic-number corollaries, the separate one-step heterogeneous cone and its finite benchmark, or any general sharp bound without the stated base hypothesis.

The three source modules separate the uniform polynomial slack, two concrete lifted colorings, and the graph/weighted optimality and perturbation statements.

## Replay

Lean 4.32.2, Mathlib commit 905b95818eb32af7874a58b427f50c1711a5e96c.

```sh
sha256sum -c SHA256SUMS       # or shasum -a 256 -c SHA256SUMS on macOS
lake exe cache get Mathlib.Tactic
lake build
for mod in WeightedMycielskiSlack WeightedMycielskiCuts WeightedMycielskiGraph; do
  lake env lean "$mod.lean"
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$mod"
done
```

`VERIFICATION.txt` records a fresh extraction build with cached pinned Mathlib, then separate local kernel replays. It is not an audit of Mathlib itself. The audited declarations use only standard Lean axioms (or subsets). No added axioms, `sorry`, or `native_decide`.
