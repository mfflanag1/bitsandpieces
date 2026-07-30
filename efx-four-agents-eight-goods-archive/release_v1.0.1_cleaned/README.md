# Complete EFX for Four Additive Agents and Eight Goods

> **Cleaned copy, 26 Nov 2026.** This folder is a copy of the small files of release
> [`v1.0.1`](https://github.com/mfflanag1/efx48-hybrid-proof/releases/tag/v1.0.1) (tag commit
> `a07e6c8`). Changes from the tag: a `LICENSE` file was added; local home-directory paths in
> 11 audit JSONs were replaced by `<workspace>/`, and the audit hash chain was re-issued to match
> (old and new hashes and how to verify both: [`CHAIN_REISSUE.md`](CHAIN_REISSUE.md)); the paper's placeholder
> byline was replaced by the author's name and an AI-use note, a few phrases in the paper and
> the release notes were reworded, the paper files were renamed `paper/paper.*`, and the PDF
> was rebuilt; `review/` and the 1.67 GB proof assets were left out (links and hashes in
> `../README.md`). The scope sentences below are the July 2026 text: Alkassar, Fouz and
> Mehlhorn (arXiv:2608.08590, 9 Aug 2026) have since covered four agents with up to nine goods.

This repository is the public review package for a computer-assisted proof of:

> Every nonnegative additive valuation instance with four agents and
> eight indivisible goods admits a complete EFX allocation.

The main entry point is the
[paper](paper/paper.pdf). The release is a research preprint
and proof artifact for expert review; it has not yet been externally peer
reviewed.

## Five-minute explanation

An allocation is EFX when no agent envies what another agent has after any
single good is removed from the other agent's bundle.

The proof assumes that a counterexample exists, then:

1. uses openness of the no-EFX set to perturb any nonnegative counterexample
   to a strictly positive one;
2. uses published smaller-case EFX theorems and a Lean-checked reduction to
   narrow every possible counterexample to eight ranking cells;
3. enumerates the 1,701 ways to partition eight goods into four nonempty,
   unlabeled bundles;
4. turns ownership feasibility into a perfect-matching question for each
   partition;
5. encodes each terminal cell as exact rational linear arithmetic; and
6. checks a cvc5 CPC proof of inconsistency for every cell with Ethos.

The eight CPC proofs contain 13,812,082 proof-step lines and occupy 1.668 GB
before compression. A separate direct-allocation encoding also closes all
eight cells.

## What is checked where

- `formal/efx48/`: the structural mathematical reduction in Lean.
- `formal/efx48/EFX48/Perturbation.lean`: the kernel-checked extension from
  nonnegative to positive weights.
- `scripts/audit_independent_formula_semantics.py`: an independent parser
  checks the exact SMT formulas against a separate mathematical
  specification.
- `scripts/audit_cpc_formula_assumptions.py`: all 545,360 SMT assertions are
  matched, in order, to all 545,360 permanent CPC assumptions after expansion
  of the CPC term DAG; the recorded mismatch count is zero.
- `scripts/audit_cpc_relocation.py`: confirms that public proof relocation
  changed only two include lines per CPC file and left every proof body
  byte-identical.
- `scripts/replay_release_ethos.py`: replays all eight relocated proofs with
  Ethos.
- `scripts/analyze_hall_witness_patterns.py`: validates the 191-partition
  anchored family and adversarially tests Hall-mask compression.

This is a hybrid proof, not a claim that 13.8 million solver proof steps are
replayed inside Lean's kernel. The remaining trust boundary includes the two
published input proofs, Lean and pinned dependencies, Ethos and the pinned CPC
signature, the independent parser, and the hand-reviewed correspondence
between the parser specification and the Lean predicates.

## Reviewer route

1. Read the [paper](paper/paper.pdf).
2. Read the
   [breakthrough-conversion audit](https://github.com/mfflanag1/efx48-hybrid-proof/blob/v1.0.1/review/EFX48_BREAKTHROUGH_CONVERSION_20260730.md)
   and [proof guide](https://github.com/mfflanag1/efx48-hybrid-proof/blob/v1.0.1/review/EFX48_PROOF_GUIDE.md).
3. Choose the
   [fair-division](https://github.com/mfflanag1/efx48-hybrid-proof/blob/v1.0.1/review/INDEPENDENT_REVIEW_FAIR_DIVISION_20260730.md) or
   [formal-certification](https://github.com/mfflanag1/efx48-hybrid-proof/blob/v1.0.1/review/INDEPENDENT_REVIEW_FORMAL_CERTIFICATION_20260730.md)
   review track.
4. Record findings with the
   [expert checklist](https://github.com/mfflanag1/efx48-hybrid-proof/blob/v1.0.1/review/EXPERT_REVIEW_CHECKLIST.md).

The two reports in `review/` (at the tag; not copied here) are independent internal adversarial reviews.
They both returned conditional acceptance and both identified the
Lean-to-SMT semantic bridge as the highest-value target for external review.
They are evidence of inspection, not external endorsement.

## Immutable release

The corrected paper, source archive, formulas, and CPC files are attached to
the GitHub
[`v1.0.1` release](https://github.com/mfflanag1/efx48-hybrid-proof/releases/tag/v1.0.1).
Repository-level release immutability is enabled before publication, locking
the release tag and assets after publication. `release/SHA256SUMS` provides
an additional content-addressed check.

Version `v1.0.0` remains immutable as a historical release. Version `v1.0.1`
supersedes its strict-positivity scope and significance wording; the eight
terminal formulas and CPC proof bodies are unchanged.

After downloading and extracting the proof bundle:

```sh
cd efx48-proof-assets-v1.0.1
shasum -a 256 -c MANIFEST.sha256
python3 scripts/audit_cpc_formula_assumptions.py . \
  --output /tmp/formula-cpc-assumption-audit.json
```

On macOS ARM, extract `tools/ethos-macOS-arm64.zip`, then replay all proofs:

```sh
python3 scripts/replay_release_ethos.py . \
  --ethos /absolute/path/to/ethos \
  --output /tmp/relocated-ethos-replay.json
```

The bundled executable is for convenience. Reviewers may instead build or
install Ethos 0.2.3 independently.

The Hall-pattern analysis is also relocation-safe:

```sh
python3 scripts/analyze_hall_witness_patterns.py \
  --witnesses audits/favorite-211.deletion-witnesses.json \
  --output /tmp/favorite-211.hall-patterns.json
```

The expected output has 34 deletion witnesses, 4,386 obstructed graphs, 426
distinct graph signatures, and an invariant anchored family of 191
partitions.

## Rebuild the Lean layer

The pinned toolchain is declared in `formal/efx48/lean-toolchain`.

```sh
cd formal/efx48
lake build
lake env lean AxiomAudit.lean
```

The expected axiom output contains only `propext`, `Classical.choice`, and
`Quot.sound`; it contains neither `sorryAx` nor a native-computation axiom.

## Scope

The theorem treats exactly four agents and eight goods. It closes the first
previously open four-agent additive cell beyond the general \(m\le n+3\)
boundary. It does not establish EFX for four agents with an arbitrary number
of goods or settle the general additive EFX conjecture. Certified finite
search at \(m=n+4\) has recent precedent in the three-agent monotone case, so
this package does not claim methodological priority or a field-level
breakthrough.
