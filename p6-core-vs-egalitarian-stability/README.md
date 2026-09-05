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
- No Lean formalization. The finite claims are exact-arithmetic computations, and the proof is short and checkable by hand.

## Changes in this copy
The byline, address and e-mail were removed. The AI declaration was shortened to one sentence. In the supplement, the name was removed from `LICENSE` and `README.md` and `SHA256SUMS` was updated for those two files. Nothing else was changed.

## Licence and credits
Code is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
