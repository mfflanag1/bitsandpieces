# v1.0.1 — Nonnegative-domain and referee-hardening release

This immutable review release supersedes v1.0.0. The theorem now covers every
**nonnegative** additive four-agent, eight-good instance. A Lean-checked
uniform perturbation converts any hypothetical nonnegative counterexample to
a positive one before the unchanged terminal-cell reduction.

The significance claim is also corrected: this is the first previously open
four-agent additive cell beyond \(m\le n+3\), not the first \(m=n+4\) result
and not a methodological first. Akrami et al.'s three-agent/seven-good
monotone result is direct precedent for certified finite search.

Included in the repository:

- the revised 14-page paper and LaTeX source;
- the complete Lean source and pinned dependency manifest;
- independent formula, assumption, and relocation audit programs;
- the proof guide, expert checklist, two internal adversarial reports, and a
  calibrated breakthrough-conversion audit;
- a formal statement of the 191-partition anchored contested-favorite lemma;
  and
- an exact Hall-pattern audit over 34 deletion witnesses and 4,386 obstructed
  feasibility graphs.

Attached release assets:

- `efx48-proof-assets-v1.0.1.tar.zst`: eight exact SMT formulas, eight
  relocated CPC proofs, pinned CPC signatures, audit records, provenance
  records, and replay programs;
- `efx48-submission-v1.0.1.pdf`: the paper;
- `SHA256SUMS`: hashes for the downloadable assets.

Verification completed before publication:

- Lean build and axiom audit: passed;
- exact formula semantic audit: 8/8 cells passed;
- formula-to-CPC audit: 545,360/545,360 ordered assumptions matched, zero
  mismatches;
- CPC relocation audit: all eight bodies byte-identical after replacing only
  the two host-specific include lines;
- relocated CPC replay: 8/8 returned `correct` from Ethos;
- direct-allocation cross-encoding: 8/8 terminal cells unsatisfiable.
- nonnegative theorem: pinned Lean 4.32.1 build and axiom audit passed;
- clean-source replay: 70/70 source members built in a new temporary project;
- Hall-pattern audit: the invariant family census is 131+60=191, and the
  current graph sample needs ten Hall masks in its unique minimum cover.

The paper and README state the hybrid trust boundary and known limitations.
The eight formulas and CPC proof bodies are byte-identical to v1.0.0; the
new work is the nonnegative closure, corrected exposition, analytic target,
and updated source/audit provenance. Final asset digests are in
`release/SHA256SUMS`.
