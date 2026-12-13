# Cyclic matching with one shared ordered bucket side (Lean)
 
The Lean headline is `CyclicBuckets.exists_stable_cyclic_partition` in
`Unique.lean`. For (m=d+1) cyclic sides, of equal finite cardinality,
rankings describe each side's preferences over the next side (lower natural
rank is better). All closers on the last side strictly prefer every member
of a lower-numbered bucket on side 0 to every member of a higher-numbered
bucket. There are at most (m) members of each bucket. All other ranks and
within-bucket ranks are unrestricted. There exists a stable matching: every
agent occurs in exactly one cyclic tuple, and no cyclic tuple makes all
its members strictly better off. The motivating statement has (m≥3) and
strict complete preferences; the Lean theorem takes (m≥2) and numerical
ranks, including ties, with the same all-strict blocking notion. Balanced
sides are represented by copies of the same finite index type (transport
by choosing an enumeration for each side; no dependent relabeling wrapper
is included). The market can be empty.

The proof establishes actual finite peel existence, not only stability
conditional on certificates. Residual top-successor cycles are nonempty
with length a multiple of (m). They start at side 0 and are cut into
consecutive full tuples. Balanced removal strictly decreases common residual
cardinality; ranks, times, all certificate conditions and tuple
partition are derived from the resulting finite plan. The existence proof
uses classical choices, so it is not an extracted executable or verified
runtime bound.

`Barrier.lean` independently formalizes one three-side, four-agent-per-side
profile with strict complete lists and one width-four bucket. All three
orientations of the unique first six-cycle's contiguous cut, combined with
all four two-by-two residual completions, have a blocking tuple. The same
profile has a different stable matching. This is a barrier to this cut-and-
peel procedure, not a nonexistence example or a statement of sharpness for
general existence. The barrier is proved by `decide +kernel` over explicit
finite sets; it does not use native trusted compilation.

Context: [Tohid Atashbar, arXiv:2612.06382](https://arxiv.org/abs/2612.06382).
The restricted shared-bucket result and exact fixture formalized here are
from the accompanying private Bits and Pieces proof. This package does
not resolve the unrestricted size-six problem, strong stability, or the
behavior of other procedures.

## Replay
Install the pinned Lean 4.32.2 using elan. On a networked clean extraction,
run `lake exe cache get` for required Mathlib artifacts and then
`./replay.sh`. The exact Mathlib revision is
`905b95818eb32af7874a58b427f50c1711a5e96c`. The verification logs used an
existing cache at the exact locked revision in a fresh extraction. The replay
runs checksums, Lake build, and one independent kernel recheck per module.
Axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`
(or subsets), with exact outputs recorded.
