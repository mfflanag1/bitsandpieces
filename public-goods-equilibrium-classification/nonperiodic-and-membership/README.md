# Nonperiodic public-goods patterns and the unrestricted membership boundary

For every fixed response sequence that is not eventually periodic, nontrivial equilibrium existence is NP-complete on a class of graphs of bounded maximum degree, via many-one reductions. The degree bound depends on the fixed pattern, not the input. No computability assumption on the complete pattern is required for this restriction.

On arbitrary graphs, for every fixed pattern T, equilibrium existence is decidable exactly when the unary bit language of T is decidable, and is in NP exactly when that unary language belongs to NP and coNP. Thus the general bounded-degree hardness result does not assert unrestricted NP membership for a noncomputable sequence or merely from computability.

Together with the separate eventual-period packages and Gilboa's earlier finite-pattern theorem, the remaining tractable patterns are monotone patterns and the two pure alternating words. Earlier general finite-pattern hardness is under Turing reductions, not claimed as many-one here.

    sha256sum -c SHA256SUMS
    node replay.cjs

Exact fixtures check power-of-two sequences and their complement at bounded degree, as well as both directions of unary bit query, with an independent exhaustive check of the small bipartite query family. These corroborate, not replace, the analytic proofs.
