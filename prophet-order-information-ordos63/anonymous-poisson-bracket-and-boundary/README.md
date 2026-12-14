# A certified bracket and exact stopping boundary for shared-value Poisson decoys

The infimum of the anonymous optimum in this restricted Poisson family lies between 0.8244 and 0.824633117513808. The packet also derives the optimal acceptance boundary in closed form for both the finite homogeneous and Poisson models, and records a finite million-draw upper witness. It does not settle any unrestricted sharp guarantee.

Run `sha256sum -c SHA256SUMS`, then `node replay-boundary.cjs`, `node replay-upper.cjs`, and `node replay-lower.cjs` with Node 18+. The full lower replay is the slowest (2,741 accepted parameter cells); no external dependencies.
