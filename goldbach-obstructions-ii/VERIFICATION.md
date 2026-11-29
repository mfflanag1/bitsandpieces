# Verification record (staging replay, 29 November 2026)

All commands below were run inside this folder (`goldbach-obstructions-ii/`). Nothing was staged with git, committed, pushed, or published, and the companion v1 directory `goldbach-obstructions/` was left untouched.

## Lean

Toolchain: `leanprover/lean4:v4.32.1`. Mathlib is `v4.32.1` at rev `520045ab14e26149ee970e2e617ca04b09bde5d6` (`lean/lake-manifest.json`).

The library `GoldbachObstructionsII` formalizes the three Tier 0 elementary algebraic cores of Theorems B, C (Part 1), and D1 across 2,796 total lines of Lean source:

| File | Lines | SHA-256 |
|---|---:|---|
| `GoldbachObstructionsII/SignedIharaBass.lean` | 1,283 | `8c37f600c285c3b714a61b1947c11dd4f9b211a0b94a22010f50a106c7d57338` |
| `GoldbachObstructionsII/HybridAdversary.lean` | 608 | `a624c9881f1b9aafa306425309698767955c7537234c5f3afe9049d1741c79dc` |
| `GoldbachObstructionsII/TakagiCollar.lean` | 820 | `3853578b2620d12d0166d4744575f211d2cb9e1b5a1fec5f48e04255b678cec4` |
| `GoldbachObstructionsII.lean` | 3 | `f26bdf7f4a32a0244a27bdcb3bec956c9cca153bb2aac22274d3057ebdd520a9` |
| `Audit.lean` | 82 | `7eb0b2796fa00ca5d1b8839ba8805de21be46b7c6f2daf5fb053a043e2bb8392` |

Replay. A local `.lake/packages` was symlinked offline to an existing Mathlib v4.32.1 checkout, so no network fetch was required:

```
lake build                 ->  Build completed successfully (3507 jobs), 0 errors, 0 warnings
lake env lean Audit.lean   ->  exit 0
```

Audit result:
- There are 32 `#check` and 32 `#print axioms` commands in `Audit.lean` (15 in `SignedIharaBass`, 8 in `HybridAdversary`, 9 in `TakagiCollar`).
- All 32 headline declarations depend strictly on `[propext, Classical.choice, Quot.sound]`; zero non-standard axioms appear.
- Source scan: `grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide' lean/` returns 0 hits.
- `.lake/` was deleted after the replay, and `lean/SHA256SUMS` was generated and verified via `shasum -a 256 -c SHA256SUMS` (all 8 files `OK`).

## Paper

The manuscript `paper/obstructions_ii.tex` is a self-contained `amsart` (11pt, 1.1in margin) typesetting Theorems A, B, C (including Part 2b Bombieri–Vinogradov dichotomy up to $P_0=N^{1-\varepsilon}$), D1, and D2 with strict Tier 0 / Tier 1–2 / Tier 3 (`[GRH]` & empirical) separation, bibliography, formal-verification inventory matching `lean/Audit.lean`, prior-art caveats, and AI disclosure.

```
latexmk -pdf -interaction=nonstopmode obstructions_ii.tex
  -> Output written on obstructions_ii.pdf (24 pages, 618166 bytes)
  -> 0 LaTeX errors, 0 LaTeX warnings, 0 undefined or multiply-defined references
```

Auxiliary files (`.aux`, `.log`, `.out`, `.fls`, `.fdb_latexmk`, `.toc`) were removed after compilation.

`paper/obstructions_ii.pdf` SHA-256: `7124abe97b3afbe7cbcc32d9818ff284f624d3178d40cbe0a7eff599326ee752`.

Tools: `latexmk` 4.88 and `pdfTeX 3.141592653-2.6-1.40.29` (TeX Live 2026).

## Checks

Python 3.10.14 with `numpy`. All data is bundled self-contained inside `checks/data/zeros_q100.json.gz` (836,830 bytes, deterministic gzip, SHA-256 `decb2e6c7a5d6f1e87a1360ce47220de18069f609c5bb4107ad16a335c29deb8`), containing all 1,816 primitive Dirichlet $L$-function characters for $q\le 100$ with $0<\gamma\le 50.0$ computed via PARI/GP.

Command run inside `checks/`:

```
python3 -I -B -W error verify_obstructions_ii.py > out/verify_obstructions_ii.out
```

Result: exit code `0`, zero warnings, total runtime **`42.49s`** ($\le 180\text{s}$), all 5 suites PASS:

| Suite | Scope | Runtime | Result |
|---|---|---:|---|
| Suite 1 | Theorem A ($A_{3,z}^{\mathrm{orb}}$: $\delta_{\mathrm{crit}}=0.092034$, $c_3(0.08)=0.264301$, exact $q=1$ repair, pair-free orbit construction, BV / $U^s$ / almost-all $M$ / GRH boundary checks) | 5.20s | PASS |
| Suite 2 | Theorem B (Signed Ihara–Bass polynomial identity, $\operatorname{Tr}(B^{2r})$ Chebyshev collapse for $r\le 6$, Ramanujan trichotomy, $g_{\mathrm{tower}}$ rank-$1$ saturation on boxes & $3$-tensors, and sharpness counterexamples) | 0.73s | PASS |
| Suite 3 | Theorem C ($g_{P_0,\chi}$ zero prime defects, Ramaré identity, exact $\mu_p(\chi)$ & universal lower bound, sub-exponential $P_0$ Rayleigh outlier, width sharpness, and Part 2b BV dichotomy to $P_0=N^{1-\varepsilon}$ with $C(\chi_8)\approx 2.1131$) | 6.67s | PASS |
| Suite 4 | Theorem D1 (Takagi factorization $M^{(p)}=\frac{p}{p-1}U^TDU$, unitarity of $\tilde{U}$, $M_0^*M_0=I-\overline{\mathbf{c}}\mathbf{c}^T$, and exact Weyl singular-value bounds on $K_{\mathrm{off}}^{(p)}$ across all 22 primes $5\le p\le 89$) | 0.23s | PASS |
| Suite 5 | Theorem D2 (PARI/GP $q\le 100$ archive integrity across 1,816 chars; $Z_\tau^{(\Lambda_{\mathrm{II}})}$ and $Z_\tau^{\mathrm{high}}$ across 617 prime-collar chars & 168,636 distinct-modulus pairs; moments, self-GUE, cross-$L$, $a$-twisted $\mathrm{sinc}^2$ attenuation, low-zero preservation, composite-collar all-$g$ coupling, and genuine FFT minor-arc $L^2$ Cauchy–Schwarz floor) | 29.60s | PASS |

## Path and PII scan

A recursive scan across every text file, the decompressed `checks/data/zeros_q100.json.gz`, and the extracted text of `paper/obstructions_ii.pdf` for absolute home paths, local usernames, email addresses, and internal working-directory paths returns 0 hits.

Root `SHA256SUMS` covers every shipped file in `goldbach-obstructions-ii/` and passes `shasum -a 256 -c SHA256SUMS` with exit code `0`.
