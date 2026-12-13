# Two-facility location: a 3.5562 upper bound on Ptolemaic metrics

The report-independent Proportional–Global Pair mixture is strategyproof on Ptolemaic metrics by Ma–Peng. This package sharpens the approximation guarantee from 11/3 to **3 + 1/(4√6−8) ≈ 3.55618622**, assuming the optimum is attained. The proof obtains the stronger profile-by-profile dispersion bound for Proportional by a triangle-only refinement of Jia’s fixed-anchor argument. No matching general lower bound is claimed.

Separately, for at most three occupied sites, the exact worst-case frontier is the published line frontier: the new part is the matching upper bound for arbitrary metric triangles, including noncollinear profiles. A further asymptotic result covers fixed finite supports with two dominant populations. Jia already resolves the exact frontier for every profile on the real line.

```sh
shasum -a 256 -c SHA256SUMS
node replay.cjs
```

The replay checks 1,376 weighted triangle fixtures, 500 four-to-eight-site shortest-path metrics, and two near-extremal line families. See PROOF.md for the analytical bounds and AUDIT.md for verification scope.
