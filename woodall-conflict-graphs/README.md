# Minimum-dicut conflict graphs at τ = 3 (Woodall's conjecture)

**Status.**

- The structural lemmas are PROVED: Triangle Lemma, modularity, Odd-hole Reduction Lemma, Parity Lemma.
- "No induced C₅, C₇, C₉ in any τ = 3 conflict graph, for any number of vertices" is COMPUTER-ASSISTED: a hand reduction to a finite problem P_m, then exhaustive SAT and brute force.
- The census to 7 vertices is CHECKED-NUMERICALLY.
- The perfection conjecture is OPEN for odd holes of length ≥ 11.
- Review so far is AI-only; no human referee.

**Update (26 Nov 2026).** The provenance-complete P₉ replay finished on 16 Aug 2026 (1,350/1,350 INFEASIBLE), but earlier records still listed it as "pending". Its shard hashes match the current code, and the aggregate re-check passes (details below).

**Minor reproducibility finding.** The retained symmetry-off P₇ runner (`run_nodedup7.py`) uses the slower default generator family and does not finish in reasonable time. A direct all-877-partition run with the modular family does reproduce INFEASIBLE in 18 minutes (`checks/p7_all877_mod.py`; see `checks/README.md`). No verdict changed.

Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction; not independently refereed.

## What is here

| path | what |
|---|---|
| `note.md` | Two-page summary: main theorem, proof structure, how each computation was checked |
| `paper/main.pdf`, `paper/main.tex` | The 35-page manuscript (see "Changes" below) |
| `code/` | The computation tree the manuscript cites. Manuscript paths such as `perfection2/…` and `results/…` are relative to `code/` |
| `code/perfection2/` | P_m decider (`pm_sat.py`), solver-free enumerator (`pm_enum.py`), C brute force (`pm_brute.c`), replay driver (`run_modular_sweep.py`), quotient certificate (`dedup_sound.py`), controls, logs |
| `code/perfection2/p9_checked/` | The P₉ replay: four shards, one JSON record per representative |
| `code/results/` | Census, C̄₇, odd-hole and Q8.1 logs; internal development reports |
| `checks/` | Re-runs made on 26 Nov 2026 (`checks/README.md`) and their outputs |

## The P₉ replay, verified

1. **The shards are complete and consistent.** The four shards hold 1,350 distinct `result` records, each with status INFEASIBLE and 0 models. There are:
   - no budget records;
   - no duplicates;
   - indices exactly 0..1349;
   - one `shard-summary` per shard, each with `remaining_partitions: 0`.

   Every header records the partition digest b6a56e26e859…ca8a, solver Glucose 3 and `gen_order = mod`.
2. **The source hashes match.** The recorded SHA-256 of `pm_enum.py` (e9a9e219…), `pm_sat.py` (3cef596e…) and `run_modular_sweep.py` (3f3301dd…) equal the shipped files and the source repository's current files.
3. **The aggregator passes.** `run_modular_sweep.py aggregate` re-enumerates the D₉ quotient, checks the digest and every record's blocks and canonical form, and returns `"verdict": "INFEASIBLE"` (`checks/out/p9_aggregate.json`).
4. **A fresh solve matches.** 20 representatives (indices ≡ 0 and ≡ 67 mod 135) were solved again from scratch. Each matches its stored record in status, models, clause and variable counts.

The result still depends on the D₉ quotient certificate (`dedup_sound.py`, re-run and passing). There is still no all-21,147-partition P₉ run and no DRAT proof log.

## Changes from the source manuscript

- **Byline.** The byline is now "Maxwell Flanagan" only; the two AI systems previously listed as co-authors are removed. The acknowledgment now carries the AI-use sentence.
- **P₉ status.** Observation 8.8 and the reproducibility paragraph now cite the completed replay (`p9_checked/`). The date line notes the November status update.
- **Unchanged.** No mathematical content was changed.
- **Status notes in `code/`.** Dated update notes were added to `code/perfection2/P9_STATUS.md` and `PROGRESS.md`; the original text is kept.
- **Hygiene.** In 12 scripts under `code/breakthrough/` and `code/general/`, hard-coded absolute paths were replaced by paths relative to the script.

## Reproduce

Requirements: Python 3.10, python-sat 1.9, networkx 3.4 and PuLP 3.3 (see `code/ENVIRONMENT.txt`), plus a C compiler. The quick checks below take about 10 minutes in total; the full list with timings is in `checks/README.md`.

```
cd code/perfection2
python run_modular_sweep.py aggregate p9_checked/shard-*.jsonl     # P9 replay check, ~2 s
python -O dedup_sound.py                                           # D7/D9 quotient certificate, ~30 s
python run_modular_sweep.py run --m 7 --output /tmp/p7.jsonl       # P7 from scratch, ~1 min
cc -O3 -o pm_brute pm_brute.c && ./pm_brute 5                      # independent brute force
```

The full P₉ sweep takes about 15 CPU-hours (four shards ran in parallel, about 3.7 h each).

## Not included, and why

- **Third-party material.** Excluded: the survey PDF the source tree kept in `results/` (Feofiloff) and text extractions of Abdi–Cornuéjols–Zlatin in `general/`, both copyrighted. Also excluded: compiled binaries, `__pycache__` and LaTeX build files. No other third-party code is present. The sibling `gravity/` and `laplacian/` folders were never copied.
- **The 15–20 page cut.** Not done, by request. `note.md` summarizes the paper instead.
- **Lean.** Skipped: no small finite core is obvious.
  - The Triangle Lemma and reduction lemmas are general (all N) lattice arguments, weeks of formalization.
  - The finite parts are SAT instances of about 2.5M clauses, with no proof logs. A DRAT/LRAT re-run with a certified checker would be the right next step, not Lean `decide`.
- **The long re-runs.** The full P₉ sweep (about 15 CPU-hours) and the exhaustive n = 7 perfection census were not re-run; their archived logs are included.
- **Related work.** Abdi–Cornuéjols–Liu–Silina (2026) is not yet discussed in the manuscript.
