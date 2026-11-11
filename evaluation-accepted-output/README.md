# The cost of an accepted output: failed attempts, repeated runs and selected success in AI agent evaluations

**Status: EMPIRICAL** (measured on the public METR Time Horizon 1.1 and 1.0 run files, with small formal propositions checked on explicit examples). The costs assume a human fallback, and for 18 of the 20 configurations they are estimated from token counts at list prices. Reviewed by AI models only; no human referee has read it.

## The result
A producer who needs an accepted output pays for failed attempts, for review, and for a person to finish the work when an attempt fails. The paper evaluates GDPval's "try once, then fix" cost run by run on METR's public runs, under policies that decide before the attempt.

- **GPT-4 0314 and o1-preview** (the two configurations with recorded cost). Attempting every task with human fallback costs 1.080 and 0.989 of human-only cost. A success-conditioned calculation gives 0.982 and 0.904. Routing on a task's other runs gives 0.996 and 0.929.
- **The other 18 configurations** (token-priced). Without review, routing does worse than attempting every task for 11 of them. With review priced at 24% of human cost, routing beats the better constant policy for 16 of them and saves 26–44% of human cost for GPT-5 and later.
- **Repeated runs.** Outcomes are persistent within a task, so a retry adds little and a prior run is informative for routing.
- **Selection.** Routing fixes which tasks an agent is used on, so success among selected tasks can move either way while fixed-task success rises.

## Contents
- `paper/`: the anonymized manuscript (`manuscript.tex`, `manuscript.bib`, `figures/`) and `manuscript.pdf` (21 pages, standard `article` layout), rebuilt with no undefined references.
- `supplement/`: code and aggregate outputs (`cost_routing/`, `repeated_runs/`, `selection/`, `formal_checks/`, `token_update/`), README, `SHA256SUMS`. METR's raw run files are **not** included.
- `checks/`: the 26 Nov 2026 reproduction logs and regenerated text outputs.

## What was checked (26 Nov 2026)
The two METR run files were downloaded from `METR/eval-analysis-public` at commit `52cb829c…` to a scratch directory; their SHA-256 hashes match the README. The full pipeline was then run on a copy of the supplement with Python 3.10.14, numpy 2.2.6 and pandas 2.3.3. The paper's outputs for `cost_routing/` and `selection/` were made with Python 3.13.

| Check | Result |
|---|---|
| `SHA256SUMS` of the supplement | all 109 files OK (110 after `fetch_metr_runs.sh` was added on 26 Nov) |
| All 15 steps of the README (routing, verification, ex-ante bootstrap, v = 0.24 row, descriptives, recompute fixes, repeated runs, selection, saved-results check, formal statements, GDPval arithmetic, token update, Figure 1, Table 6 rows) | every step exits 0; `verify_release.py` and `verify_saved_results.py` print PASS; every formal statement prints PASS |
| Regenerated CSV/JSON/TXT outputs compared byte by byte with the shipped ones (79 files) | 77 identical. The other two differ only in the recorded software versions and runtime (`VERIFICATION_24_OUTPUT.txt`, `RAW_REPRODUCTION_RECEIPT.json`) |
| Sample descriptives, recompute-fixes output, GDPval arithmetic, token-update stdout, LaTeX rows of Table 6 | identical |

## Data, licensing and attribution
All measurements come from METR's public Time Horizon run files (METR, `eval-analysis-public`, https://github.com/METR/eval-analysis-public, commit `52cb829c7a2efb2d659285c4b1768d191d97f8d2`; METR, "Time Horizon 1.1", 29 Jan 2026, https://metr.org/blog/2026-01-29-time-horizon-1-1/; Kwa et al., "Measuring AI Ability to Complete Long Software Tasks", arXiv:2503.14499, 2025). Credit for the underlying runs and task metadata is METR's.

**Licensing.** METR's repository has no licence file (rechecked 26 Nov 2026), so no permission to redistribute the raw files has been granted. This folder therefore ships **no raw METR files and no run-level rows**. It ships only derived aggregate tables needed to reproduce the paper's tables and figures: per-(configuration, task) attempt counts, success rates and mean costs; policy totals and cost ratios; and bootstrap draws of those aggregate statistics. These contain METR task identifiers and human-time estimates per task. The CC BY 4.0 licence below covers this folder's own analysis and outputs; it grants no rights in METR's data. The raw files come from METR via `supplement/fetch_metr_runs.sh`, which checks their SHA-256.

## Reproduce
`sh supplement/fetch_metr_runs.sh` downloads the two `runs.jsonl` files and checks their SHA-256; then follow `supplement/README.md`. The full pipeline takes about 5 minutes. Re-run on 26 Nov 2026 (after decision 4): the fetch script downloaded both files with matching hashes; `reproduce_metr.py`, `verify_saved_results.py` (PASS), `rerun_repeated_attempts.py` (outputs byte-identical), `check_formal_statements.py` (PASS) and `sample_descriptives.py` (identical) ran on a copy; supplement `SHA256SUMS`: 110 OK. The raw downloads were then deleted.

## Not included / not done
- METR raw run files (no licence), and the SWE-bench and BRIDGE run files behind Appendix D (third-party).
- Some Section 7 intervals come from saved outputs of an earlier analysis. They are hash-checked, not regenerated; the supplement README says so.

## Changes in this copy
The author block (name, e-mail) was removed. The manuscript now uses the standard `article` class with the same page geometry, fonts and author-year citations as before, and `plainnat` for the references, so it builds with a standard TeX installation (`latexmk -pdf manuscript.tex` in `paper/`); the page count is unchanged (21). The AI statement was shortened to one sentence. The supplement is unchanged.

## Licence and credits
Code is MIT (`LICENSE`); text and aggregate outputs are CC BY 4.0 (`LICENSE-TEXT`). The aggregate outputs are derived from METR's public runs and contain task identifiers but no run-level rows. Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.

## Internal notes (remove before publishing)
- Decided 26 Nov: ship derived aggregates only, with METR attribution, a fetch script and the licensing note above. If METR adds a licence, it could be cited here.
