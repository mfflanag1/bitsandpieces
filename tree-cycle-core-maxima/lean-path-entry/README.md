# Tree-Cycle Core Maxima: protected entry on a path (Lean)

This add-on formalizes the manuscript's **Theorem (Entry on a path)**, labeled `thm:entry`, from [the paper at the pinned source commit](https://github.com/mfflanag1/bitsandpieces/blob/7fdd44ee240efca3ca119eb833c6bdf75a92379d/tree-cycle-core-maxima/paper/manuscript.tex#L1014). It is a formal verification of the existing result, not a new theorem about arbitrary graphs.

## Exact statement

The exported main theorem is `TriMarket.Gaps.PathEntry.protected_entry_numbered_path_coalitional`. Given finite sector and label types, a numbering of the sectors that identifies the sector graph with a path, nonnegative graph-supported pair values, any entrant `(d,e)`, and any `z` in the core of the subgame without that entrant, one core allocation of the original market simultaneously:

1. Pays the entrant exactly `M.v univ - M.v (oldCoalition d e)`.
2. Pays every player outside sector `d` at least the corresponding amount in that **same prescribed** payoff `z`.

`oldCoalition d e` is `univ.erase (d,e)`. The reduced-core premises are efficiency on that set and all coalitional inequalities on its subsets, as in the manuscript. The core and characteristic function are the original `GMarket.core` and `GMarket.v`. Values of `z` on the erased coordinate are neither constrained nor used. No claim is made about protecting the other payoffs in sector `d`. Endpoints, a single label, and the degenerate one-sector path are included. An equivalent version uses team-cover constraints in place of the old subgame's coalitional constraints.

The proof includes the manuscript's signed flow-cover lemma, over arbitrary real adjacent-pair and vertex weights and arbitrary permitted subsets of players across sectors. Instead of assuming a linear-programming or network-integrality theorem, it reduces to a signed square assignment with sufficiently many return dummy nodes. The permutation's moved support is in bijection with its front-to-back dummy segments, even when multiple dummies lie in one permutation orbit. An unused dummy projects the checked assignment dual to nonnegative prices. Matchings and payoffs are translated back to the repository's actual coalition definitions. The endpoint proof establishes the exact residual maximum and the interior proof splits and rejoins the prescribed old core, including both side worth identities. This package claims the entry theorem and its needed lemmas, not the separate subsidy result, arbitrary-tree protected entry, or every adjacent result in the paper.

## Source and dependencies

- Repository: `mfflanag1/bitsandpieces`, base commit `7fdd44ee240efca3ca119eb833c6bdf75a92379d`, Tree-Cycle Core Maxima.
- Lean `4.32.2` (`f3b06c705e6c85f5314019d5d3baab0fec5b580c`); Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`. Exact dependency revisions are in `lake-manifest.json`. This is an isolated replay, not a build of the original upstream 4.32.1 project.
- This standalone replay includes only the support modules needed by path entry, including the constructive assignment-dual proof. The bundled support sources match those in the pinned replay archive; the separate tree lower-bound theorem is not imported or included here.
- `NEW_MODULES.txt` lists this add-on's source files only. Keep support copies as a replay harness, not a wholesale replacement for originals. Entry points are `TreeCycle/Gaps/PathEntryReindex.lean` and `TreeCycle/Gaps/PathEntryGraph.lean`.

## Replay

With Elan providing this toolchain, in a clean extraction:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
bash replay.sh
```

The verification log records the initial clean standalone replay with pinned cached dependencies; this public directory keeps only the dependencies of the path-entry theorem. `replay.sh` builds this project, runs `AuditPath.lean`, and invokes Lean’s kernel replay checker for every new module. The stated main results rely only on `propext`, `Classical.choice`, and `Quot.sound`.

All code is provided under the bundled MIT license. The existing scientific result remains credited to the manuscript and its cited sources.

