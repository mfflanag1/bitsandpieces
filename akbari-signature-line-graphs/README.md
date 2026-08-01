# Signature of line graphs: the minimum order of a counterexample and the unicyclic case

**Status.**
- **Theorem 1.1** (the minimum order is 14): **COMPUTER-ASSISTED**. It rests on an exhaustive exact-integer evaluation of all relevant graphs of order ≤ 13. A second, independently written program confirmed it for all of order 12, exactly, and for all of order 13 in floating-point screening mode, with exact re-evaluation of every graph not cleared by the screen.
- **Theorem 1.2** (unicyclic graphs): **PROVED** by hand in the paper.
- The paper has been reviewed by AI models only (Codex and Claude referee passes); no human referee has read it.

## The result
The signature s(H) of a graph H is the number of positive minus the number of negative adjacency eigenvalues. Akbari, Elphick, Kumar, Pragada and Tang (2026) conjectured that s(L(G)) ≤ 1 for every connected graph G. Paone (2026) and Francis–Uptain (2026) refuted this with the same 14-vertex graph; the refutation is theirs. This paper adds two results:

1. **The minimum order of a counterexample is exactly 14.** Every connected graph of order ≤ 13 with n ≤ m ≤ 2n − 2 has s(L(G)) ≤ 1. That edge range is the only one where the conjecture was open, and at order 13 it contains 22,117,866,527 graphs.
2. **Unicyclic graphs.** If G is connected and unicyclic with cycle length L, then s(L(G)) ≤ 1 when L ≡ 1 (mod 4) and s(L(G)) ≤ 0 otherwise, and both bounds are attained.

As consequences, Paone–Paone's bound 2s ≤ c(G) + 1 holds for all connected graphs of order ≤ 13, and 2s ≤ c(G) holds for bipartite G with c(G) ≤ 1.

## Contents
- `paper/`: the anonymized manuscript (`manuscript.tex`, `manuscript.bib`) and `manuscript.pdf` (13 pages), rebuilt with no undefined references.
- `supplement/akbari_supplement_2026-11-17_anonymized.zip` (13 MB): the full supplementary package as one ZIP: C and Python programs, the preserved first-build executable, the result files of every order-12 and order-13 shard, logs, manifests and `SHA256SUMS` (41,558 files, about 99 MB on disk unzipped). See "Supplement ZIP" below.
- `lean/`: Lean 4 certificates for the order-14 witness G⋆ (inertia (9, 0, 7), s = 2), Lemmas 4.1–4.3 and the attainment examples; see `lean/STATEMENTS.md`.
- `checks/`: logs of the 26 Nov 2026 re-run of `run_checks.sh`.

## What was checked (26 Nov 2026)
`SHA256SUMS` of the original ZIP contents: all 41,558 files OK. Then `sh run_checks.sh b054924.txt` ran on a copy (macOS arm64, Apple clang, nauty `geng`, Python 3.10.14). The OEIS b-file was downloaded for the run, and its SHA-256 matches the one in the supplement README.

| Step | Paper | Result |
|---|---|---|
| `witness_check.py`: the 14-vertex graph G*, three independent inertia computations | §3.4 | In(L(G*)) = (9, 0, 7), s = 2; PASS |
| `small_examples_exact.py` | §§4–5 | PASS |
| `engine_vs_exact.py`: both C builds against rational elimination on all 12,112 connected graphs of orders 2–8 | §3.4 | 0 mismatches; PASS |
| `overflow_bound.py` | Remark 3.2 | bit bounds as stated |
| `unicyclic_check.py 13`: 21,871 unicyclic graphs, identity (8), Lemmas 4.1–4.4, Theorem 1.2 | Remark 4.5 | PASS |
| `independent_small_orders.py --n11` (program F) | Table 1, §5 | max s = 1 through order 11; no violations of 2s ≤ c+1 |
| `run_small_orders.sh`: both builds, orders ≤ 9 and the order-10/11 bands, with `geng -u` counts | Table 1 | all counts MATCH (order-11 band 28,908,704) |
| `rank_sweeps.sh`: unicyclic (orders 12–18) and bicyclic (orders 12–17) graphs | §5 | 0 hits, max s = 1 |
| `aggregate_n12.py`, `aggregate_n13.py`, and the drivers' `--aggregate-only` | §3.3, Table 2 | PASS: complete shard sets, sentinels equal to logs, empty hit and fallback files, per-m totals equal to the `geng -u` counts |
| `replay_sample_n13.py`: 35 order-13 shards (26,386,299 graphs) regenerated and evaluated | Remark 3.2, §3.4 | result lines byte-identical; largest intermediate 24 bits; PASS |
| `oeis_counts.py b054924.txt` | §3.2 | PASS |
| Program P on the order-10 band (1,335,628 graphs) | Table 1 | best s = 1, 0 hits |
| `run_checks.sh` overall | | **PASS**. 34 min wall time while other jobs shared the CPU (nominally 12). 15 of the 18 step logs are byte-identical to the shipped ones; the other three differ only in timestamps and the order of parallel lines |

## Supplement ZIP
The ZIP is the 17 Nov 2026 supplement ZIP rebuilt with the anonymized `LICENSE`, `README.md` and `SHA256SUMS` (see "Changes in this copy"); every other file is byte-identical, in the same order.

| File | SHA-256 |
|---|---|
| `akbari_supplement_2026-11-17_anonymized.zip` (shipped; 13,196,460 B) | `20d5b5958f53c4b8db97830e73292f7999599df76a33373334c5d091edd40789` |
| original ZIP (not shipped; carries the name; 13,196,497 B) | `1d65a7c2808d82ec3808b8fc0bb5745a4a07c44f5ebe8cc56720233218643d37` |

Unzip and verify:
```sh
shasum -a 256 supplement/akbari_supplement_2026-11-17_anonymized.zip   # or sha256sum; compare with the table
unzip -q supplement/akbari_supplement_2026-11-17_anonymized.zip -d supplement/
cd supplement/akbari_line_graph_signature
shasum -a 256 -c SHA256SUMS | grep -vc ': OK$'   # prints 0: all 41,558 files OK
```
On 26 Nov 2026 the shipped ZIP was unzipped into a fresh directory: `SHA256SUMS` gave 41,558 OK and 0 failures, and `witness_check.py`, `small_examples_exact.py`, `overflow_bound.py` and `unicyclic_check.py 13` passed from it. Later on 26 Nov the ZIP was rebuilt once more, with the same entries in the same order, to remove the placeholder author line from `LICENSE` and `README.md` (and the two matching `SHA256SUMS` lines); a fresh unzip of the shipped ZIP again gave 41,558 OK and 0 failures.

## Reproduce
```sh
# after unzipping as above, from supplement/akbari_line_graph_signature
pip install -r requirements.txt
sh run_checks.sh path/to/b054924.txt     # about 12 minutes; needs a C compiler and nauty's geng
```

## Not included / not done
- **Not re-run:** the order-12 and order-13 enumerations themselves (about 19 hours), program P at order 11 (several hours), and program I's full order-12/13 runs (13 hours with 8 workers). Their stored result files are aggregated and checked above (complete shard sets, sentinels, counts against `geng -u` and OEIS). A sample of 35 order-13 shards (26.4 M graphs) was regenerated and evaluated byte-identically.
- **The OEIS b-file** is not redistributed (CC BY-SA 4.0). Download it from https://oeis.org/A054924/b054924.txt.
- **No third-party papers** (Paone; Francis–Uptain; Akbari et al. are cited only).
- **Lean covers only the finite witness and Lemmas 4.1–4.3** (`lean/`). The exhaustive part has 22 billion graphs, which is not feasible in Lean; Theorem 1.2 is proved by hand.

## Changes in this copy
The byline, address and e-mail were removed. The AI declaration was shortened to one sentence. In the supplement, the name was removed from `LICENSE` and `README.md` and the two `SHA256SUMS` lines were updated; the ZIP was then rebuilt from these files (the original ZIP is not shipped because it carries the name). The supplement had already replaced local paths with `<package>`/`<home>` placeholders.

## Licence and credits
Code is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.

## Internal notes (remove before publishing)
- Size: decided 26 Nov. The 41,558 loose files (99 MB) were replaced by the single 13 MB ZIP plus hashes. 
