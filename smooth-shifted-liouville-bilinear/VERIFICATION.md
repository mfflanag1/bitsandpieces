# Verification record (staging replay, 29 November 2026)

All commands below were run inside this folder. Nothing was committed, pushed, or published.

## Lean

Toolchain: `leanprover/lean4:v4.32.1`. Mathlib is `v4.32.1` at rev `520045ab14e26149ee970e2e617ca04b09bde5d6` (`lean/lake-manifest.json`).

Modules and SHA-256 digests (`lean/SHA256SUMS`):

| File | SHA-256 |
|---|---|
| `SmoothShiftedBilinear.lean` | `01cec604135ff8d30cdc3ced8b76ba68f46ccf6efcce788b924eac34a02c9257` |
| `SmoothShiftedBilinear/BalancedWall.lean` | `2d5b879cd9072cb87ded6b9f3bac7fb1fb3df8684514a5f8fe82ad8ba2257732` |
| `SmoothShiftedBilinear/ParityCounterexample.lean` | `a3c5589344d5c91a27eb3cd883eb1e4fc2da3fc22bccfdc9856d4be1c981f469` |
| `Audit.lean` | `111d66f83d88ec6066ed12e418df913821ceef357249c9ba3622ad2592748b1d` |

Replay. A temporary local `.lake/packages` symlink was pointed at an existing offline Mathlib `v4.32.1` checkout, so no network access or cache download was run:

```sh
lake build                  # Build completed successfully (8658 jobs).
lake env lean Audit.lean    # exit 0
```

Audit result:
- `Audit.lean` runs `#check` on 17 headline declarations and `#print axioms` on all 35 theorems (24 in `SmoothShiftedBilinear.BalancedWall`, 11 in `SmoothShiftedBilinear.ParityCounterexample`).
- Every single `#print axioms` reports strictly a subset of `[propext, Classical.choice, Quot.sound]`:
  - 1 declaration depends on no axioms (`ParityCounterexample.chi4_eq_of_mod_eq`);
  - 4 declarations depend only on `[propext, Quot.sound]` (`chi4_periodic`, `remark15_beta1_even_mod_zero`, `remark15_coprime_forces_g2_eq_one`, `remark15_coprime_eliminates_counterexample`);
  - 30 declarations depend on `[propext, Classical.choice, Quot.sound]`.
- Source scan: `grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide' lean/` returns zero hits.
- `.lake/` was removed cleanly after verification and `lean/SHA256SUMS` was verified with `shasum -a 256 -c SHA256SUMS` (all 7 files `OK`).

## Paper

Source: `paper/smooth_shifted_liouville_bilinear.tex` (`amsart`, 11pt, 1.1in margin).

```sh
cd paper
latexmk -pdf -interaction=nonstopmode smooth_shifted_liouville_bilinear.tex
```

Result:
- Output written on `smooth_shifted_liouville_bilinear.pdf` (**25 pages, 637,125 bytes**).
- `0` LaTeX errors, `0` warnings, `0` undefined or multiply-defined references or citations.
- All auxiliary files (`.aux`, `.log`, `.out`, `.fls`, `.fdb_latexmk`, `.toc`) were removed after compilation.
- `paper/smooth_shifted_liouville_bilinear.pdf` SHA-256: `713a5becdbbf8186006f6d1f4ffcc25a7aeebde27fcd1d45a826ae102c3752a0`.
- Tools: `latexmk` 4.88 and `pdfTeX` 3.141592653-2.6-1.40.29 (TeX Live 2026).
- Bibliography note: Assing–Blomer–Li (2021) uses the verified *Adv. Math.* **393** article number `108076` (`arXiv:2005.13915`).

## Checks

Python 3.10.14 (pure standard library only, isolated bytecode-free mode).

| Command | Runtime | Result |
|---|---|---|
| `python3 -I -B verify_smooth_shifted_bilinear.py` | 56.62 s | `ALL VERIFICATION TESTS PASSED` (`out/verify_smooth_shifted_bilinear.out`, exit code `0`) |

Summary of verified checks in `checks/out/verify_smooth_shifted_bilinear.out`:
- `[TEST 1.0–1g]`: Prop. 2.1(1) $k$-step recursion ($j = 1 \dots 14$, invariants exact, $r_{14} - 1 = 1.024 \times 10^{-8}$); `NA-BFI-3`, `NA-BFI Thm 1` (200 exact points), `NA-BFI Thm 4`, `NA-BFI Thm 5*` (309 exact pairs + `99/284 < 3/8` corner + `+3/50` boundary counterexample), `T7+` (2,988 exact points + `+23/960` counterexample); Prop. 2.3 All-$a$ `NA-Maynard-8.3` (3,526 exact cases, all `< 0`); 40 exact $p$-adic Kloosterman DP pairs (`max_err = 3.55e-15`, contraction `-31/64 < 0`).
- `[TEST 2a–2e]`: exact Linnik $k = 7$ identities (`y_i > 1`, 1,666 $z_2$-rough integers $\le 5{,}000$: `mu_err = 0`, `Lambda_err = 7.11e-15`); Part A / Lemma 6.2 / `T7+` / `M3-5.4` exact Fraction margins; full-continuum interval-arithmetic branch-and-bound across $\alpha_1 \in [2\delta, \frac{1}{4}+\frac{\delta}{2}]$ (`0` survivors across all 3 complement intervals, 100% canonical confinement across all 3 critical bands with `max_dev <= 3.56*d`); `(1/4)^4` barrier at both $\Theta = 7/32$ and $\Theta = 0$; finite-$N$ exact decomposition $Q = Q_A + Q_{B1} + Q_{B2}$ at $N = 2^{18}$ and $N = 2^{10}\cdot 3^6$.
- `[TEST 3a–3d]`: exact 4-rung 1D balanced-wall ladder (`89/96`, `137/144`, `185/192`, `100%`); off-line Multiplicative Large Sieve + Poisson strict power saving on `323/323` exact Fraction points; exact 1D obstructions (`1/18` / `+1/12`, `10/19` / `+2/15`, KS tie `1`); finite-$N$ balanced and off-line sanity checks at $N = 200{,}000$ and $N = 2 \cdot 99991$.

## Path, PII, and Hygiene Scan

Scans across the entire folder confirm zero occurrences of local home paths, local usernames, email addresses, local OCR filenames or line numbers, or internal working labels.

## Integrity

`SHA256SUMS` covers every shipped file in this folder and passes `shasum -a 256 -c SHA256SUMS` with exit code `0`.
