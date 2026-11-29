# Verification record (staging replay, 29 November 2026)

All commands below were run inside this folder. Nothing was pushed or published.

## Lean

Toolchain: `leanprover/lean4:v4.32.1`. Mathlib is `v4.32.1` at rev `520045ab14e26149ee970e2e617ca04b09bde5d6` (`lean/lake-manifest.json`).

Modules and SHA-256 digests (recorded in `lean/SHA256SUMS`):

| File | SHA-256 |
|---|---|
| `Audit.lean` | `39098210182d11585f7c20d8c3428c1d2181eb294aaf83e49c1fdc40548a8253` |
| `CorradiKatai.lean` | `61ac0f045f00b9e2962fee7cbc8ad037102fd338b263d13c0c70c9f12fd08612` |
| `CorradiKatai/GridShiftAverage.lean` | `13dc4a3e5bf3122496cf2d98bf5fa2f1af37c16f4b3cfc882f9c5a5e4973b643` |
| `CorradiKatai/HypergraphBarrier.lean` | `ed74fb40a169e8672d97d5f8acb59b8ac99e22a49b3560bfa1c3c018df59bfa8` |
| `CorradiKatai/ParameterCerts.lean` | `bf41c81a36d84a26585360bf405d778a16dbc8cc843190d9b80192bc1acf2dde` |

Replay. A local `.lake/packages` symlink to an existing Mathlib v4.32.1 checkout was used for offline building, so no `lake update` or network cache download was run.

```
lake build                   ->  Build completed successfully (3108 jobs).
lake env lean Audit.lean     ->  exit 0
```

Audit result:
- 38 `#print axioms` declarations checked across `HypergraphBarrier` (21), `GridShiftAverage` (9), and `ParameterCerts` (8).
- All 38 report ONLY `[propext, Classical.choice, Quot.sound]`; no other axiom appears.
- `#check` displays the statements of 14 headline theorems (`hypergraph_amgm_bound`, `hypergraph_amgm_strict`, `hypergraphCeiling_unique_max_two`, `k_band_hypergraph_barrier`, `iwaniec_effective_ceiling_one_ninth`, `kmt13_abel_ceiling_one_ninth`, `grid_shift_average_exact`, `finite_X_W_moment_le`, `grid_shift_average_W_bound`, `real_char_imprimitive_mod_sixteen_dvd`, `regimeIII_valid`, `regimeIII_headline_certs`, `regimeIIIBilin_headline_certs`, `raw_lower_bound_all_regimes`).
- Zero Lean compiler warnings on any project module.

Source scan: `grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide' lean/` finds 0 hits.

Note on exact rational check: Lean certification of `ParameterCerts.regimeI_II_thresholds` revealed that Regime I's exact exceptional-set exponent is `1 - 60 z_1 = 0.9773856082...` (strictly above `0.97738`, below the rounded `0.9774`). The manuscript Theorem 3(4) and Lean certificate were updated to the exact strict lower bound `0.97738` (Regime III's `0.70702732... > 0.7070` was already strictly valid).

`.lake/` was deleted after the replay, and `lean/SHA256SUMS` was verified with `shasum -a 256 -c SHA256SUMS`.

## Paper

```
latexmk -pdf -interaction=nonstopmode corradikatai_powers_of_two.tex
  -> Output written on corradikatai_powers_of_two.pdf (34 pages, 677749 bytes)
  -> 0 LaTeX warnings, 0 undefined or multiply-defined references, 0 hyperref warnings
```

Auxiliary build files (`.aux`, `.log`, `.out`, `.fls`, `.fdb_latexmk`) were removed after compilation.

`paper/corradikatai_powers_of_two.pdf` SHA-256: `f93830603ecf857739b04ea1b5b2b01d4d1e508032b4371339898ee19665d83d`.

Tools: latexmk 4.88 and pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026).

Bibliography cross-check: Citations for Balog–Granville–Soundararajan (2013, *Ann. Math. Qué.* 37, no. 1, 3–30), Koukoulopoulos (2013, *Compos. Math.* 149, no. 7, 1129–1149), Huxley (1972, *Invent. Math.* 15, 164–170), Iwaniec (1974, *Invent. Math.* 23, 97–104), Jutila (1977, *Math. Scand.* 41, no. 1, 45–62), and Shiu (1980, *J. Reine Angew. Math.* 313, 161–170) were verified directly against the bibliography of Klurman–Mangerel–Teräväinen (arXiv:1909.12280). Unverified page ranges were omitted rather than guessed.

## Checks

Python 3.10.14 (standard library only).

| Command | Runtime | Result |
|---|---|---|
| `python3 -I -B verify_corradikatai.py > out/verify_corradikatai.out` | 25.21 s | `ALL 4 VERIFICATION SUITES PASSED CLEANLY` (exit code `0`) |

Suite summary from `checks/out/verify_corradikatai.out`:
- **Suite 1 (Section 2 primitives):** Lemma 2.1 exact `Fraction` block-compression & trace (`N = 16, 11, 42; m = 1, 2`), Lemmas 2.2 & 2.4 exhaustive check (`h = 16 > P_0 = 5`; 104 qualifying, 104 primitive), Lemma 2.7 forest path-hitting (200 random trees), Lemma 2.9 two-block rerooting (150 trials, 78 reversed-order hits), Lemma 2.13 finite-cylinder Möbius truncation (150 families $\times$ 32 states $\times$ 3 $t$-values), Lemma 2.18 (max bad/$(r^* + 1) = 2.60 \le 10$) & Lemma 2.19 exact `Fraction` percolation (160 cases).
- **Suite 2 (Sharp cancellation & localization):** Sharp Lemma 2.21 exact `Fraction` check (300 trials, max/ub $= 0.4917 < 1$), Lemma 2.16 Bonferroni (max err $8.57\times 10^{-16}$), exact binomial identity & Active-Set identity, truncation scales $K_{\mathrm{cut}}, r_C, r_Z$, exact finite-$X$ $W/W^2$ moments ($X = 1\dots 2000$) & Grid-Shift Averaging (err $0.0$), and non-periodic $M_r$ spectral probe ($M \ll Q_S = 15015$).
- **Suite 3 (Regimes & effective analytic chain):** Regimes I, II, III, and III-Bilin admissibility and headline metrics, effective KMT margins, two-scale Landau–Page checks, Lemma 3.6 ($b = 4\dots 24$), Proposition 3.5 exact Abel summation with $S_{\lceil v\rceil}$ (err $2.2\times 10^{-15}$), and $\sum_{q \le 3000} \varphi(q)^{-2} = 3.3892 < 4$.
- **Suite 4 (Theorem 4 sharp `1/9` barrier):** $r = 2\dots 6$ hypergraph AM–GM bounds, exact rational ceilings `1/14718` (Iwaniec-Effective) and `4/441` (KMT-1.3 Abel) vs. unsharpened `1/41` (`4.266x` boost), and $K = 1\dots 5$ multi-band simplex barrier checks.

## Path, PII, and integrity scan

Scans across the entire folder for absolute home paths, local usernames, email addresses, and internal draft filenames return 0 hits. Top-level `SHA256SUMS` covers every shipped file and passes `shasum -a 256 -c SHA256SUMS` with exit code `0`.
