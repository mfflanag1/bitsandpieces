# Exact count-n EFX instances for additive goods beyond m = n+2

Maxwell Flanagan. Working paper v1.0, 17 Oct 2026; repository folder prepared 26 Nov 2026.

## Results and status

**1. Six explicit instances with exactly n EFX allocations. PROVED, by exhaustive enumeration.**
- The instances are strictly positive additive valuation matrices.
- Each has exactly n labelled EFX allocations, out of n^m:
  - n allocations at (n, m) = (4,7), (5,8), (6,9);
  - 4 allocations at (4,8), (4,9), (4,10).
- So at these six cells the minimum number of EFX allocations over additive instances is at most n. Neoh–Teh's general upper bound is n!.
- **Lean kernel check:** five of the six cells are kernel-checked over all labelled allocations: (4,7), (4,8), (4,9), (5,8) and (4,10). (6,9) is not.

**2. Generalized parking criterion. PROVED (manuscript, Section 3; elementary).**
- Take an EFX allocation of all goods but one.
- An explicit observer–host inequality is necessary and sufficient for placing the last good at a chosen host.
- Certificates are given for the six witnesses.

**3. Bounded counting theorem. CHECKED-NUMERICALLY (computer-assisted).**
- Claim: every 4 × 7 additive matrix with entries in {1,2,3,4} has at least 4 EFX₀ allocations.
- Method: counting-CEGAR with CP-SAT, then an independent CNF of the terminal master, which is UNSAT with a DRAT proof checked by drat-trim.
- Trust boundary: the CNF translation is argued in the paper but not formally verified. drat-trim is not a verified checker. The Z3 replay timed out and is not used as evidence.
- **Caution:** the printed (4,7) witness of result 1 lies *outside* the {1..4} box. Results 1 and 3 together do **not** give an equality "minimum = 4" in the box.

**Not claimed:**
- an unrestricted counting theorem;
- any new existence result. For four agents and m ≤ 9 goods, existence is due to Alkassar–Fouz–Mehlhorn, [arXiv:2608.08590](https://arxiv.org/abs/2608.08590).

**Review status:** model-only reviews so far; no human specialist has read it.

The manuscript is [`reproduction/paper/main.pdf`](reproduction/paper/main.pdf) (11 pages), with source [`main.tex`](reproduction/paper/main.tex).

## What was re-run on 26 Nov 2026 (on this copy)

| Check | Command (from `reproduction/`) | Result |
|---|---|---|
| Witness counts: three in-package counters (two pure Python, one NumPy) on all six matrices | `python3 -I -B repro/counting_witnesses/verify_all.py --output …` | **PASS**: counts 4, 5, 6, 4, 4, 4 over 16,384 / 390,625 / 10,077,696 / 65,536 / 262,144 / 1,048,576 allocations; EFX₀ and EFX⁺ counts agree. [`rerun_2026-11-26/witness_run.json`](rerun_2026-11-26/witness_run.json) |
| Generalized-parking certificates | `python3 -I -B artifacts/generalized_parking/verify_certificates.py` | **PASS**, all 7. [log](rerun_2026-11-26/parking_certificates.log) |
| CNF rebuilt from the shipped terminal pool (`results/countpool_K4_complete.json`, 1,240 allocations) with the shipped encoder | [`rerun_2026-11-26/rebuild_cnf.py`](rerun_2026-11-26/rebuild_cnf.py) | Byte-identical to the archived CNF: SHA-256 `ccc2aa45…a166`, 13,684,928 bytes, 282,029 variables, 600,624 clauses. |
| DRAT proof of that CNF (decompressed into scratch space; the same file is now shipped) | `drat-trim rebuilt.cnf proof.drat -i` | **`s VERIFIED`**; 645,356 of 3,796,424 lemmas in core; 205 s. [log](rerun_2026-11-26/drat-trim_on_rebuilt_cnf.log) |
| Lean kernel checks (below) | `lake build` | Pass; axioms `propext`, `Classical.choice`, `Quot.sound` only. |

Earlier (26 Nov sweep), a separate model-written NumPy counter also reproduced all six counts.

The drat-trim binary used was a local build with SHA-256 `a46c0c71…e37`; its source says "Last edit: April 21, 2024". I did not confirm that it matches the pinned commit `2e3b2dc` recorded in `DRAT_CERTIFICATE.json`.

## Lean

The library is in [`lean/`](lean/), with a statement map in [`lean/STATEMENTS.md`](lean/STATEMENTS.md).

For each matrix `M` the main theorem is

```lean
theorem efx0_count_Goods47 : (Finset.univ.filter (IsEFX0 MGoods47)).card = 4
```

- `IsEFX0` is defined with `Finset` sums over allocations `Fin m → Fin n`.
- The kernel evaluates a Boolean checker on every allocation, split into chunks of 4,096 or fewer allocations, each its own `decide +kernel` theorem.
- A general lemma (`efxGoods_iff`, `card_filter_eq_countP`) proves that the checker agrees with `IsEFX0` and that the list enumeration is a bijection onto allocations.
- No `sorry`, no `native_decide`, no new axioms.

| Instance | Allocations | Lean theorem | Status |
|---|---:|---|---|
| (4,7) | 16,384 | `efx0_count_Goods47` (= 4) | kernel-checked |
| (4,8) | 65,536 | `efx0_count_Goods48` (= 4) | kernel-checked |
| (4,9) | 262,144 | `efx0_count_Goods49` (= 4) | kernel-checked |
| (5,8) | 390,625 | `efx0_count_Goods58` (= 5) | kernel-checked |
| (4,10) | 1,048,576 | `efx0_count_Goods410` (= 4) | kernel-checked |
| (6,9) | 10,077,696 | — | not attempted: about 10 CPU-hours at the observed ~3 ms per allocation |

Each instance also has `pos_*`, a check that all entries are positive.

## The DRAT proof (included)

**The DRAT proof is now included** (added 26 Nov 2026), xz-compressed, at
[`reproduction/repro/countcegar_k4/certificates/countcegar_K4_sat.cadical-1.9.5.binary.drat.xz`](reproduction/repro/countcegar_k4/certificates/countcegar_K4_sat.cadical-1.9.5.binary.drat.xz).
It is a byte-identical copy of the file in the private Zenodo package (`ZENODO_RELEASE.zip`, SHA-256 `130f8a13…2a92c`, not yet deposited).

| | Value |
|---|---|
| Compressed SHA-256 (the shipped `.drat.xz`) | `ddcad227664410e4e3552bd774ea369888dae4e56093a3016a4ce880eb549977` |
| Compressed size | 38,753,120 bytes (under GitHub's 50 MB warning limit) |
| Uncompressed SHA-256 (binary DRAT) | `710c51bd36addd3d1ea73c14d902d2b1d9aba23cafcd4874ef1d21daf2779a5b` |
| Uncompressed size | 134,426,255 bytes |

Both hashes were recomputed on the shipped copy and match `DRAT_CERTIFICATE.json`.

**How to verify it** (from `reproduction/`; needs drat-trim, about 1.5–3.5 minutes and about 150 MB of temporary disk):
```
python3 -I -B ../rerun_2026-11-26/rebuild_cnf.py . results/countcegar_K4_sat.cnf     # rebuilds the CNF; prints ccc2aa45…a166 13684928
python3 -I -B repro/countcegar_k4/verify_drat.py --hash-only                       # checks CNF and both proof hashes (seconds)
python3 -I -B repro/countcegar_k4/verify_drat.py --checker /path/to/drat-trim      # decompresses to a temp dir and runs drat-trim
```
Or by hand: `xz -dc …binary.drat.xz > proof.drat && drat-trim results/countcegar_K4_sat.cnf proof.drat -i` should end with `s VERIFIED`.

Run on 26 Nov 2026 on a scratch copy of this folder: `--hash-only` gives `HASHES_PASS`; the full check gives `VERIFIED` in 83 s ([`rerun_2026-11-26/verify_drat_on_shipped_proof.json`](rerun_2026-11-26/verify_drat_on_shipped_proof.json)). CaDiCaL 1.9.5 can regenerate a proof in about 4 minutes from the rebuilt CNF, but CaDiCaL proofs are not guaranteed to be byte-reproducible, so the shipped file is the one the hashes refer to.

## What is not included, and why

**Two large files are omitted:**
- `results/countcegar_K4_sat.cnf` (13.7 MB). It can be rebuilt byte-for-byte from the shipped pool with `rerun_2026-11-26/rebuild_cnf.py` (hash above).
- `results/countcegar_K4_complete_model.pbtxt` (9.5 MB), a CP-SAT model export that is not evidence for the claim.

Their hashes are in `repro/countcegar_k4/MANIFEST.json`. `verify_drat.py` needs the CNF rebuilt first (commands above); `make_manifest.py` also needs the `.pbtxt`, which is not shipped.

**Other changes from the Zenodo package:**
- Email and city were removed from the manuscript byline, and the PDF was rebuilt.
- Absolute local paths were stripped from three logs, so their bytes now differ from `RELEASE_MANIFEST`/`SHA256SUMS`:
  - `results/countcegar_slot_boundary.json`;
  - `results/countcegar_K4_reconstructed.json`;
  - `repro/countcegar_k4/certificates/cadical-1.9.5.solve.log`. In this log the machine hostname was also replaced by `<host>`, and its recorded hash was re-issued in `DRAT_CERTIFICATE.json` and `MANIFEST.json`; see `HASH_REISSUE.md` for the old and new hashes.
- `LICENSE_SCOPE.json` and the other root files describe the Zenodo ZIP and still list the omitted files.

**Not done:**
- **An infinite family with exactly n EFX allocations at m = n+2.** It would close Neoh–Teh's [n, n²] gap; not attempted, since it is new research rather than packaging.
- **Bibliography fixes listed in the 9 Nov assessment:** Mahara's journal version and Lim–Neoh–Teh 2026. Not done; the nine-goods paper (Alkassar–Fouz–Mehlhorn) is already cited, and the manuscript text is unchanged apart from the byline.
- **A verified DRAT check** (cake_lpr on LRAT). Not attempted.

## Licences

- Manuscript, text and data: CC BY 4.0.
- Original code: MIT.
- Canonical texts and the per-file scope are in `LICENSES/`, `RIGHTS_AND_ATTRIBUTION.txt` and `LICENSE_SCOPE.json`.
- New files added in this folder (`lean/`, `rerun_2026-11-26/`): MIT (code) and CC BY 4.0 (text).
- Root `LICENSE` (MIT, a copy of `LICENSES/MIT-original-code.txt`) and `LICENSE-TEXT` (CC BY 4.0 notice) were added on 26 Nov so that every folder of the repo has the same two files.
- No third-party solver binaries or papers are included.

Prepared with AI assistance (Anthropic Claude: Claude Fable 5.1, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol, gpt-6-astra) under the author's direction; not independently refereed.
