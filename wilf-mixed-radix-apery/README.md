# Mixed-radix Apéry criteria for Wilf's conjecture

Two related restricted sufficient conditions for Wilf's conjecture. The multiple-element residue-box estimate extends the stated single-element and many-low-generator criteria of [Chatterjee, Mandal and Mohan (arXiv:2612.02495v1, Theorem 1.4)](https://arxiv.org/html/2612.02495v1). The companion addendum constructs explicit infinite families in every fixed box dimension k≥2, at multiplicity of order ρ^(2+2/k). Wilf's conjecture remains open in general; no priority claim or comparison against every other known sufficient criterion.

- [Criterion](criterion/): complete proof, source comparison, explicit cubic family, and one exact Apéry-set computation.
- [All-k families addendum](all-k-families/): general fixed-dimension infinite families and symbolic integer checks.

Both proofs are analytic using the cited theorem; the finite replays corroborate the algebra and representative computation. No Lean formalization. The original two approved packages are preserved as extracted subdirectories with their checksums. From this directory run:

```sh
(cd criterion && sha256sum -c SHA256SUMS && node replay.cjs)
(cd all-k-families && sha256sum -c SHA256SUMS && node replay.cjs)
```

Proof and replay dates: 25 December 2026. AI-assisted; not independently refereed.
