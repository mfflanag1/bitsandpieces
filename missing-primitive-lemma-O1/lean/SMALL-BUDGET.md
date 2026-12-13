# O1 partial Lean formalization: strict small-budget bound

This is the historical checkpoint; use the [current project README](README.md) for the full theorem and current replay.

This checkpoint formalizes one case of Maxwell Flanagan's [O1 all-dimensions proof](https://github.com/mfflanag1/bitsandpieces/blob/a88aa9c110491774f28f8e3f8e05db63e64eaaea/missing-primitive-lemma-O1/O1-all-dimensions.md). It is not a full formalization.

**Checked theorem:** `O1Unfolding.RankedBDD.small_budget_strict_reachable`. For an ordinary finite ranked ordered BDD on n ≥ 4 essential variables, with B ≤ 2n − 2 reachable nonterminal nodes, the minimum internal-node size D of a legal read-once decision tree for the same function satisfies the strict rational inequality

    D/B < (2^n − 1)/(2n − 1).

Branch-to-branch indices increase strictly. Reachable terminals are canonical for their Boolean label, and each reachable branch has distinct child keys. Unreachable nodes are not counted. The bound applies to any such diagram without assuming it is optimal over orders or supplying a counting schedule.

- `O1PathCounts.lean`: exact two-largest-count recurrence, singleton Fibonacci bound, mixed-layer bound, and small-budget rational arithmetic.
- `O1Unfolding.lean`: a legal read-once tree computes the same Boolean function, with exactly the recursive number of leaves, and hence D + 1 ≤ L.
- `O1ReachableSweep.lean`: essential variables are queried; the root is alone at level zero. Filtering actual reachable keys constructs the descending schedule, including skipped edges, and its charged budget counts exactly the actual reachable internal nodes.

**Not yet formalized here:** the n = 3 small-budget cases, the large-budget bound and parity equality/uniqueness, inessential-variable reduction, and the full theorem after optimization over variable orders. No complemented edges are modeled.

## Reproduce

Lean v4.32.2 (compiler f3b06c705e6c85f5314019d5d3baab0fec5b580c) / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c. From the extracted directory:

```sh
sha256sum -c SHA256SUMS  # macOS alternative: shasum -a 256 -c SHA256SUMS
lake exe cache get Mathlib.Tactic Mathlib.Data.Nat.Fib.Basic
lake build
for mod in O1PathCounts O1Unfolding O1ReachableSweep; do
  lake env lean "$mod.lean"
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$mod"
done
```

The recorded verification built all three modules from clean extracted source with pinned Mathlib dependencies already cached. The three sequential kernel replays check each local compiled module over its imports, not Mathlib itself. No Nash module is imported.
