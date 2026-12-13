# Periodic public-goods games: a complete dichotomy and robustness to transients

For fixed homogeneous strict undirected best-response patterns, nontrivial pure equilibrium is in P for pure periods 1–2 and is NP-complete (many-one) for every minimal pure period ≥3. The hardness also holds for any eventual tail of minimal period ≥3, with arbitrary finite transient. This answers a class of Gilboa's infinite-pattern question, not all infinite patterns. Eventual alternating tails with mismatched finite heads are not classified here.

    sha256sum -c SHA256SUMS
    node replay.cjs

The standalone proof gives all four modular cases and the parity algorithms. The replay instantiates both leading bits, singleton and non-subgroup cases, both transient-head mismatch bits, and a matched transient. It checks all vertices of exact witness graphs, plus the NOR singleton truth rows and a negative SAT fixture. The separate pure-period-three package records additional degree bounds not claimed here.
