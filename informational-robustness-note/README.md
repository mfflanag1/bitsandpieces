# Finite successor-graph certificates for informationally robust mechanisms

Maxwell Flanagan. Technical note, 21 October 2026 (byline and AI-use statement added 26 November 2026).

Prepared with AI assistance (Anthropic Claude: Claude Fable 5.1, Claude Opus 5.5; OpenAI Codex: gpt-6-astra) under the author's direction; not independently refereed.

## The result

The setting is a finite mechanism-design environment in the sense of Brooks and Du ("Dual Reductions", December 2025). Agents observe a fixed base information structure and may have more information than that. The question is how well a finite mechanism can be certified against all such extra information.

- **Theorem 1 (finite graph certificate). PROVED (written proof).** Take a finite participation-secure mechanism and the dual flow of its guarantee program. A finite mixed-action extension, with one prescribed successor for each action and base signal, gives a lower-bound certificate. If successor mixtures are approximated within η_i in ℓ1, the loss is at most (C/2) Σ_i R_i η_i. Here C is a common deviation flow and R_i is a payoff oscillation. The prescribed deviations form a directed graph, and the graph may cycle.
- **Corollary 2 (simplex grid). PROVED.** A full denominator-m_i grid has a binomial action count, and its certificate loss is at most C Σ_i R_i (d_i − 1)/m_i. The bound is relative to a given reference mechanism and dual flow.
- **Lemma 3 (mixed extension). PROVED.** This is standard mixed-extension invariance: if every original pure action is kept, the full guarantee is unchanged.
- **Corollary 4 (hierarchy). PROVED, existence only.** The finite graph-LP maxima are monotone and converge to the supremum finite-mechanism guarantee. No rate and no stopping rule are given. A general exhaustive hierarchy already follows from finite duality by enumerating rational multipliers, so the content is in the restricted common-flow, one-successor form.
- **Section 5 (posted-price example). CHECKED-NUMERICALLY, in exact rational arithmetic.**
  - The grid certificate is (m−1)/(2m), against a full guarantee of 1/2.
  - An alternating signal word gives a history that does not converge.
  - The C = 2 flow is a deliberate choice. The admissible C = 1 already gives an exact two-action certificate, and the checker verifies that too.

**Contribution status.** The note narrows, but does not close, the question in Brooks–Du footnote 27. It does not prove convergence of their censored-history programs or the equality of maximum guarantee and minimum potential. The note's own assessment is that it has no journal case yet. That would need an economic or structural use of the restricted certificate form. The claim-by-claim boundaries are in `CLAIMS_AND_LIMITATIONS.json`.

## What was checked, and how

| Check | What ran | Result |
|---|---|---|
| Exact example | `repro/verify_example.py` re-run on 26 Nov 2026 on this copy (Python 3.10 standard library, `fractions.Fraction`) | PASS. 4,664 scalar assertions over m = 1..32 and t = 0..41, including the C = 1 alternative. `EXACT_CHECKS.json` and `denominator_4.csv` are byte-identical to the 21 Oct receipt. |
| Proofs | Model review by Claude (21 Oct 2026), working from the paper by hand | No invalidating finding. Requested precision and claim-strength edits were incorporated. The final revised text was not re-reviewed by a second model. |
| Source comparison | Bounded comparison with Brooks–Du (Dec 2025, Jun 2026) and Myerson (Sep 2026), by a model reviewer | The restricted error bound is not stated in the inspected theorems. This is not exhaustive novelty clearance. |

The assertion count measures finite arithmetic checks. It does not count independent results. The general theorems rest on the written proofs, which only AI models have checked so far.

## Reproduce

```
python3 repro/verify_example.py --output repro/EXACT_CHECKS.json --table repro/denominator_4.csv
pdflatex note.tex && pdflatex note.tex
```

The checker needs only the Python standard library. The note needs a standard TeX installation with the article and AMS packages. It is 9 pages; the October original was 8, and the added byline and AI paragraph account for the extra page.

## Files

- `note.tex`, `note.pdf`: the note. The text is the frozen 21 Oct version (source sha256 `c154591d…e406`) with only the author line, date line and one AI-use paragraph changed.
- `repro/verify_example.py`, `repro/EXACT_CHECKS.json`, `repro/denominator_4.csv`: the exact checker and its outputs.
- `CLAIMS_AND_LIMITATIONS.json`: the claim ledger. Its source hashes refer to the locally retained copies of the cited papers, which are not included here.

## Not included, and why

- **The cited papers (Brooks–Du, Myerson).** They are copyrighted. The bibliography gives their public URLs.
- **The internal review files and rendering QA images.** These are process records; their outcome is summarised above.
- **Lean.** Not attempted. The finite example is already checked in exact arithmetic. The theorems quantify over arbitrary finite environments, and formalising the LP duality they rely on would take a long time for little gain.

## Licence

Code (`repro/verify_example.py`) is under the MIT licence. Text and data are under CC BY 4.0. See `LICENSE`.
