# Companion supplement (earlier, longer indexed supplement)

The 73-page indexed supplement of an earlier manuscript on single-owner incentives in production and flow games. That manuscript was cut down when the flagship paper in `../paper/` was written. It holds results the flagship does not contain, and it repeats some that the flagship now states better. Theorem numbers below refer to `supplement.pdf` (74 pages, including a one-page front note) and to the flagship's `../paper/manuscript.pdf`.

**Status.** Each result has a written proof in the document. Those proofs were checked by AI models only, and no human referee has read them. The finite checks below corroborate identities and certificates. They do not prove the universal or asymptotic statements. No error was found in this staging pass, but that pass was only a model spot-check (front matter, cross-references, the Section 9 constants recomputed numerically). It was not a full referee.

## Contents
- `supplement.tex`, `supplement.pdf`: the anonymized document. It builds with plain `pdflatex` with no undefined references. The PDF metadata has no author.
- `programs/`: copies of the October 2026 verifiers. They keep their original relative layout, because the runners locate each other by relative path. They need standard-library Python only. `discover_stages.py` is included only because `verify_duals.py` hashes it, and it is never run.
- `outputs/`: the 26 Nov 2026 run. `RUNLOG.txt` gives each command, its exit code and its time.

## Status by item (companion numbering → flagship)
| Item | Status | Checks (all PASS on 26 Nov) |
|---|---|---|
| §1 Thm 1.1, Cor 1.2, Prop 1.3 (sharp log K/log log K upper) | SUPERSEDED → flagship Thm 4.1, Cor 4.2, Prop F.1 | `general_production`, `hybrid` |
| §2 Thm 2.1, Prop 2.2 (simple-DAG lower, subdivision) | SUPERSEDED → Thm 4.6(i), App. E, Prop E.1 | `simple_dag_lower` |
| §3–5 pools (multi-glove) model. Lemma 5.3 and the floor-free part of Thm 5.4 | SUPERSEDED → Lemma 4.7; Thm 4.1 with Thm 4.6(iii) | `run_sharp` (24 certificates), `run_hierarchy` (14 + 24) |
| §4 Thm 4.1 explicit capped-Banzhaf constant; Thm 5.4 with the H_i/k floor; Thm 5.5; App. B | PROVED (not in flagship) | `verify_thresholds`, `verify_lower`, `verify_small_ball` |
| §6 proportional rules; §7 and App. A nonlinear escape; §8 continuous reports | PROVED | `verify_beyond`, `verify_two_pools`, `verify_continuous`, `verify_scope` |
| §9 Thm 9.1 (owner and dimension bounds) | SUPERSEDED → Thm 4.3 (d improved to (d+1)/2 by Prop 3.2) | `verify_owner_sqrt`, `verify_dimension_sqrt` |
| §10 Thms 10.6, 10.10, 10.15 and Cor 10.7 | SUPERSEDED → Thms 4.3, 4.6(ii)–(iii) | `concave_production`, `owner_count_lower` |
| §10 Props 10.3, 10.12, 10.14, 10.16 and Thm 10.13 (non-concave d) | PROVED | `resource_dimension`, `concave_production` |
| §11 fixed-mask architecture barriers (√n, √d) | PROVED, for that architecture only | `verify_finite_mask_v2`, `verify_vcap_mask`, `verify_compressed_dimension` (in `../supplement/programs/single_owner_bounds/`), `verify_transcription` |
| §12 finite sampling ("one seed for every real profile") and exact certification | PROVED. The certifier is exponential and is run only on tiny configurations | `sampling`, `seed_certificate` |
| App. E: Prop E.1 bound (k+1)/2 | SUPERSEDED → Prop 3.2 with d = k (same rule on Leontief) | `verify_pooling` |
| App. E: Shapley limits, two-pool interval [1/8, 1/(2e)], softmax, small-stage and capped-total lower bounds | PROVED | `verify_shapley`, `verify_many_owner`, `verify_frontier`, `verify_duals`, `verify_softmax` |
| App. F series-parallel (TTSP) rule; Wheatstone composition failure | PROVED | series-parallel `verify`, wheatstone `verify`, `verify_simple` |
| App. G own-report envelope: upper bound **KT** (Thm G.2), lower bound Ω(K^{1/401}/ln K) | PROVED. The growth rate is open | `monotone-envelope/verify`, `linear_envelope`, `aggregate_envelope` |
| App. H–M (projection diagnostic, cut structure, noise laws, repairs, Shapley, single-base certificates); Thm J.1 | PROVED. Thm J.1 says itself that it is superseded by Thm 1.1 | the other 16 checkers of `six_hour_campaign.json` |

Terminology: the companion's "eligible" or "own-report monotone" rule is the flagship's *admissible* rule (destruction-proof for single owners). Its factor B or C is κ, and its pools are the Leontief resources. The front note of the PDF gives the full map.

## What ran (26 Nov 2026, Python 3.10.14, `-I -B -O`, on a scratch copy)
Seventeen commands ran, each in under 2 minutes:
- The three `paper5/.../verification/run_*.py` runners. These are 6 verifiers, and their reports match the stored regression hashes.
- The 26-checker `run_all.py` of the 7 Oct campaign.
- Eleven earlier verifiers.
- The architecture transcription check.
- The flagship's `single_owner_bounds/REPRODUCE.py`, whose result JSON is byte-identical to the flagship's.

All passed. The first `verify_duals.py` run failed only because `discover_stages.py` was missing. Interpreter and scratch paths are replaced by `python3`, `<programs>` and `<outputs>`. To reproduce, run the commands in `outputs/RUNLOG.txt` from a copy of `programs/`; some scripts write reports next to themselves.

## Not done / not included
- No full human or model referee of all 73 pages, and no Lean (the results are asymptotic).
- Not included: the campaigns' plain-text proof notes and review records (private; they also link a private repository), and the discovery LP scripts (they need scipy). The LP outputs ship as data (`lp-*.json`, `network_profile_lp.json`) and are re-certified exactly by the verifiers.
- `verify_transcription.py` checks the frozen 16 Oct LaTeX fragment of §11. That fragment differs from §11 only by whitespace and one reworded step (the bound m ≤ n/2).
- The certification algorithm of §12 is checked on tiny configurations only.

## Changes in this copy
The title block, author line and author-information paragraph were removed, and PDF author metadata is empty. A front note was added. Sentences naming private files, review packages and submission status were removed or reworded. One self-reference ("Online Resource 1, theorems titled …") was replaced by `\ref`s to Thms 10.10 and 10.15. No mathematical text was changed.

Licences: those of the parent folder (code MIT, text CC BY 4.0). Prepared with AI assistance (Codex, Claude) under the author's direction; not independently refereed.
