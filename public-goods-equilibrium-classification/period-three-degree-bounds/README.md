# Pure period-three public-goods games

All six nonconstant words repeated with period three give NP-complete nontrivial pure Nash existence on strict homogeneous undirected public-goods games, by polynomial-time many-one reductions. Constants are trivial. We give degree bounds for 101, 110, 010, and 001, and a degree-residue restriction for 100. This is the pure period-three subclass of Gilboa's infinite-pattern question, not an arbitrary-period result in this file.

    sha256sum -c SHA256SUMS
    node replay.cjs

The proof verifies all reductions in both directions. The replay checks positive equilibrium witnesses for all six patterns, exact negative truth/profile fixtures, and the pin module. It corroborates the proof without supplying the hardness direction.
