# Fanout lattices: universality, good chains and sharp width

This proves Thomas's stated conjecture for finite lattices: every one has a fanout representation without imposing good chain. Minimum rotations equal the number of meet-irreducibles. Good-chain presentations exist exactly when that number equals the lattice's length. Without good chain two head alternatives per clause always suffice; with it the optimum width is unbounded even among actual priority-neutral lattices.

Read PROOF.md for precise source credit, theorem boundaries and explicit family. Genuine PN realization uses Thomas's movement synthesis theorem, not the disjoint-swap construction used to realize literal fanouts. The raw-market algorithm question is not resolved in this package.

```sh
sha256sum -c SHA256SUMS
node replay.cjs
```

Expected: B3, M3 and N5 canonical encodings; exact sharp tail width at k=2,...,8; actual 7- and 9-applicant markets with 1,536/12,904 feasible matchings, 10/18 perfect, and 7/15 priority-neutral. Mathematical proofs, not these tests, cover all k and finite lattices.
