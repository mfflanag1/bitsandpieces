# Core stability does not imply egalitarian stability: a sharp six-player counterexample

**Status: PROVED** (complete proof in the paper; Proposition 3 rests on an exact-arithmetic computation in the supplement). Reviewed by AI models only (Codex and Claude referee passes); no human referee has read it.

## The result
Dietzenbacher (2021) asked whether every game with a stable core is egalitarian stable, i.e. whether the procedural egalitarian solution always lies in the core. The answer is no:

- every game with a nonempty core that is not large has an additive translate that is not egalitarian stable;
- an explicit six-player game is exact, monotone and superadditive, and has a stable core, yet its egalitarian claims sum to 13/2 > v(N) = 6;
- six players is the minimum, by known results.

For exact games, the question was already answered by an example in Mauri Masdeu (2017).

## Contents
- `paper/`: the anonymized manuscript (`manuscript.tex`, `references.bib`) and `manuscript.pdf` (9 pages), rebuilt from that source with no undefined references.
- `supplement/`: the verification package (Python standard library only, exact rational arithmetic), with its own README, outputs and `SHA256SUMS`.
- `checks/`: the output of the 26 Nov 2026 re-run.

## What was checked (26 Nov 2026)
| Check | Result |
|---|---|
| `shasum -a 256 -c SHA256SUMS` on the original upload ZIP contents | all 13 files OK |
| `python3 verification/run_checks.py` on a copy: the claims, the additive-ray certificate (37 cells), core stability by enumeration of 20,349 bases, six negative controls | PASS in 5.9 s; stdout identical to the archived `output/run_checks.stdout.txt` |

## Reproduce
```sh
cd supplement && python3 verification/run_checks.py     # Python >= 3.9, no packages
```

## Not included / not done
- No third-party papers. The papers of Dietzenbacher (2021) and Mauri Masdeu (2017) are cited only.
- **Lean formalization** (`lean/`, Lean 4.32.1 + Mathlib, kernel-checked, axioms `propext`, `Classical.choice` and `Quot.sound` only, no `sorry` or `native_decide`). Build it with `lake exe cache get && lake build`.
  - **Certified:** Theorem 1 and the six-player game; Propositions 1–2; Table 1; Lemmas 1–4; and Proposition 3 for all t ≥ 0 (claims formula, gap, "stable iff t = 0" and round groups). The main theorems are in `lean/ResultsWave1/P6/Skel/Main.lean`, and the maps to the paper are in `lean/STATEMENTS.md` and `lean/ResultsWave1/P6/Skel/STATEMENTS.md`.
  - **Independent statement review** (`lean/STATEMENT_REVIEW_P6_SKEL.md`): faithful, with these gaps.
    - **Corollary 1 and the Section 2.3 five-player minimum** (six players is the minimum) are proved from three cited theorems. These are taken as explicit, labelled hypotheses and are not formalized:
      - Estévez-Fernández (2012): with at most five players, a stable core is large;
      - Biswas et al. (1999, Theorem 3): an exact game with at most four players has a large core;
      - Dietzenbacher (2021, Theorem 3.5): every large-core game is PES stable.

      The last is stated for egalitarian stability as defined here (N is admissible in the terminal round). Its identification with Dietzenbacher's PES stability rests on Dietzenbacher, Borm and Hendrickx (2017, p. 184), which is also not formalized.
    - **Also not formalized:**
      - DBH Lemma 3.2;
      - Â = {S : γ̂(S) = v(S)} and γ̂ ∈ UC(v) in general;
      - Sharkey's "large ⇒ stable";
      - Shellshear–Sudhölter's statements about w beyond the relabelling arithmetic;
      - van Gellekom et al.'s six-player games;
      - the Python program.
    - Lemma 4 is formalized in the restated form used in the proof of Theorem 1.

## Changes in this copy
The byline, address and e-mail were removed. The AI declaration was shortened to one sentence. In the supplement, the name was removed from `LICENSE` and `README.md` and `SHA256SUMS` was updated for those two files. Nothing else was changed.

## Licence and credits
Code is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
