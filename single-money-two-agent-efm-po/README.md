# Two-agent EFM and Pareto optimality with one money stock

The two-agent case of the single-homogeneous-money question in Bei et al. §6–7 is proved for **any finite number of indivisible items**, arbitrary nonnegative additive values, and any nonnegative stock. Both agents must value money at a positive constant rate. With strictly positive item values the proof also gives EFXM, using Definition 6 of Nishimura–Sumita. With zeros it guarantees ordinary EFM and removal of any positively valued item in the cashless bundle.

This is integral Pareto optimality, not fractional. The case of three or more agents and heterogeneous cake is not resolved. This new proof supersedes the item-count restriction of the earlier two-item package without changing that archive.

    sha256sum -c SHA256SUMS
    node replay.cjs

The replay tests 1,283 integer profiles with 0–7 items (including zero values), at 4,278 distinct profile/stock points, including zero stock and below/at/above the full-EF threshold. Exact dominance is compared against every goods assignment and a continuous interval of cash splits; there is no assumption of a discretized cash stock. The proof, not the finite replay, establishes the result for all real values and all sizes. The separate independent audit includes a distinct corroborating run.
