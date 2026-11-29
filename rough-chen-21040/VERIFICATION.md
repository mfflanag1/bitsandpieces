# Verification record (staging replay, 29 November 2026)

Environment: macOS 26.6.2 (arm64); Lean `v4.32.1` (`leanprover/lean4:v4.32.1`) with Mathlib `v4.32.1` (rev `520045ab14e26149ee970e2e617ca04b09bde5d6`); Python 3.10.14 with `python-flint 0.9.0`, `numpy 2.2.6`; TeX Live 2026 (`pdfTeX 3.141592653-2.6-1.40.29`, `latexmk 4.88`).

All commands below were run inside this folder. Nothing was staged with git, committed, or pushed.

## 1. Lean 4.32.1

Toolchain: `leanprover/lean4:v4.32.1`. Mathlib is pinned to `v4.32.1` at rev `520045ab14e26149ee970e2e617ca04b09bde5d6` (`lean/lake-manifest.json`).

Module checksums (also recorded in `lean/SHA256SUMS`):

| File | SHA-256 |
|---|---|
| `RoughChen21040.lean` | `653ba9822fd687059d6df9781df98264e8f8422dedd0bc09a8ed85d314d58dee` |
| `RoughChen21040/DispersionExponents.lean` | `5527cc2d1baff823413cc4b8b3bce7711cb44f264a147aee19cdad28a2121af8` |
| `RoughChen21040/CollarAndBarrier.lean` | `21ce46d89ee4b96d16b17977748e394609ba341274e6b3c9ba72f476402796fc` |
| `Audit.lean` | `41b28225a0071c93f6cc920aa7a15406ef9f2eda5a1229761c4f4c74210bee4a` |

Replay. A local `.lake/packages` symlink to an existing Mathlib `v4.32.1` checkout was used offline (no `lake update` or network download):

```sh
cd lean
lake build                        # Build completed successfully (823 jobs).
lake env lean Audit.lean          # exit 0
```

Audit result:
- All **27** `#check` and `#print axioms` declarations pass cleanly (`15` in `DispersionExponents.lean`, `12` in `CollarAndBarrier.lean`).
- All **27** `#print axioms` lines report strictly `[propext, Classical.choice, Quot.sound]`; no other axiom appears.
- Source scan (`grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide' RoughChen21040.lean RoughChen21040/ Audit.lean`) returns no hits.
- `.lake/` was deleted after the replay, and `lean/SHA256SUMS` was verified with `shasum -a 256 -c SHA256SUMS`.

## 2. Paper

```sh
cd paper && latexmk -pdf -interaction=nonstopmode rough_chen_21040.tex
```

Result: **25 pages** (`571,123` bytes); the log has `0` LaTeX errors, `0` undefined or multiply-defined references or citations, and `0` hyperref warnings. Auxiliary files (`.aux`, `.log`, `.out`, `.fls`, `.fdb_latexmk`, `.toc`) were removed.

`paper/rough_chen_21040.pdf` SHA-256: `10193e15461dd7c41554a520f36d8734ac9fa738917d3b21a3621eb8668fc224`.

All bibliography entries (19 items) are peer-reviewed published articles and monographs (zero unrefereed preprints; zero Lichtman v1). Both post-audit expositional polishes (uniform $0 < |a| \le C_0 x$ throughout Section 2 and explicit pointwise `[BFI86, Lemma 4]` handling for $k = 1$ with $N = u^2 < x^\varepsilon$ in Theorem 1) are incorporated in the typeset manuscript.

## 3. Python verification suite

```sh
cd checks
python3 -I -B verify_rough_chen_21040.py > out/verify_rough_chen_21040.out    # 56.07 s, exit 0
```

Recorded output (`checks/out/verify_rough_chen_21040.out`):
- **`[TEST 1]`** Cusp Kloosterman identity (`624` tuples, `max_err = 5.97e-13`), `[ABL21, Lem 3.1]` phase independence (`2,511` non-squarefree level tuples, `max_err = 3.14e-13`), exact Theorem B miracle identities and negative margins at `(1/5)^5` (`max = -13/320 < 0` vs. naive `DI82` failure `T4 = +3/10`, `T5 = +1/4`), Theorem A / Corollary A.1 reductions, and Proposition 4.1 brute-force $L^2$ check (`max ratio = 0.1964 < 1`) — **PASS**.
- **`[TEST 2]`** Critical witnesses `(1/5)^5` and `(2/5, 1/5^3)` killed `50/50` across `(23/288, 1/10)`; continuous exact-`Fraction` branch-and-bound across all `k = 1..7` simplices (`8` representative `(q1, d)` points, `sigma in {0, d, 2d}`) using strictly legal absolute-value engines certifies **`5,588` boxes, `0` real survivors**; gap tuple `x1 = q2 + d` verified killed legally via `[MayIII, Prop. 5.3]` on complement `1 - sigma - x1` — **PASS**.
- **`[TEST 3]`** Sharp barrier witness `[25/192 + eps, ((1 - t)/3)^3]` across `200` points in `(0, 23/288)` against all peer-reviewed all-$a$ engines including Theorems A & B: **`0/200` holes** — **PASS**.
- **`[TEST 4]`** Baseline audit without Theorem B confirms `0` upgraded rank-3/rank-4 prime slots at `g = 0.20912` (`25/192 < 0.20912`, `1/12 < 0.20912`) — **PASS**.
- **`[TEST 5]`** Rigorous 128-bit `flint.arb` ball arithmetic (`12,000` interval bins + sparse-table range min/max for $\Phi(\theta)$ on `[0.50, 0.60]`, `monotone_lo = True`) + IEEE-754 monotone cell bounds (`1 ± 10⁻⁹` rounding guard, mass cross-checked against exact `arb` Buchstab mass $M(g)$):
  - Baseline parity (`M3 Prop 5.3` only, `g = 0.20912`): `[5.607679e-05, 1.549910e-04]` (contains companion `[1.0126e-4, 1.0899e-4]`).
  - Theorem B upgrade at `g = 0.20912`: `[9.042443e-03, 9.612838e-03]` (`> 89.3x` boost; `T3 = [0.054489, 0.054902]`, `T4 = [0.002021, 0.002178]`).
  - Theorem B upgrade at `g = 0.21036`: `[2.580381e-04, 7.254512e-04]` (`c < 2.5804e-4`, `c/4 < 6.4510e-5`).
  - Theorem B upgrade at **`g = 0.21040`**: **`[4.430925e-05, 3.461982e-04]`** (`c < 4.4309e-5` in $H(N)$, `c/4 < 1.1077e-5` in $\mathfrak{S}(N)N/\log^2 N$; `T3 = [0.052402, 0.052621]`, `T4 = [0.001845, 0.001927]`, `M = 0.346027`, `D = 0.007360`) — **PASS**.

## 4. Pre-staging adversarial audit summary

Prior to staging, the source proofs and numerical enclosures underwent an independent zero-shared-code adversarial AI audit (which wrote an independent verifier from scratch against the published texts). That audit caught and required fixes for three substantive proof bugs—(1) removing factored-weight Theorem A from the absolute-value sum of Theorem 1 and repairing the $x_1 \in (q_2, Q]$ range via Corollary A.1 + `[MayIII, Prop. 5.3]` on $x_1$ and its complement; (2) repairing `[BFI86, §5]`, `[BFI86, (6.10)]` flat-phase Mellin separation, and the $L^2$-squared shrinkage proof of `(4.4)` in Proposition 4.1; and (3) restoring independent factored nonnegative decompositions, per-$d$ smooth bounds, and the $g'$-partition in Theorem A—together with the $1/4$ shell-normalization display in Theorem 2 and uniform $0 < |a| \le C_0 x$ statements. All repairs were incorporated and independently re-audited to a passing verdict before staging.

## 5. Hygiene and checksums

Recursive scans across all text files and extracted PDF text (`pdftotext`) for absolute home paths, local usernames, email addresses, and internal OCR/line-number references returned `0` hits. Top-level `SHA256SUMS` covers every shipped file except itself and was verified with `shasum -a 256 -c SHA256SUMS` (exit `0`).

## 6. Not done

- No human specialist review yet.
- Analytic estimates (Kuznetsov trace formula, spectral large sieve, dispersion reductions, Poisson/Mellin inversions) are not formalized in Lean; only their exact rational algebraic and exponent cores are kernel-checked.
- Fresh-environment install of `checks/requirements.txt` was not tested; the replay used the existing Python 3.10.14 environment.
