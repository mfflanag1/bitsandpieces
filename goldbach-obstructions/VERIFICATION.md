# Verification record (staging replay, 26 November 2026)

All commands below were run inside this folder. Nothing was pushed or published.

## Lean

Toolchain: `leanprover/lean4:v4.32.1`. Mathlib is `v4.32.1` at rev `520045ab14e26149ee970e2e617ca04b09bde5d6` (`lake-manifest.json`).

The project came from a private review copy of the formal project. The ten original modules (`Axioms`, `Ceiling`, `DyadicGraph`, `DyadicRange`, `EditCost`, `EightRow`, `EightRowCerts`, `Titchmarsh`, `Wheel`, `WheelModel`) are byte-identical to that copy. The three newer modules match the SHA-256 values in the review record:

| Module | SHA-256 |
|---|---|
| `PrimeSumComparison.lean` | `80a6b098c17bf8e8bbc174163d2538b9190c8c72c93051f22b25c25c2da34e3c` |
| `DyadicGraphQuant.lean` | `0a118ebecfa337cb87440e9b320c3d7f84995c6a085c02c7867a37332fa2ce7a` |
| `TitchmarshCorollary.lean` | `5d1b5da01a025932298211e36d020957425068c89a05b6e8e3ca1d6cfa5ecd07` |

Two files are new in staging:
- `GoldbachObstruction.lean`: the root now also imports the three newer modules.
- `Audit.lean`: merges the three module audit scripts, the earlier package `Audit.lean` and the declaration list of `Axioms.lean`, so it covers every headline declaration.

Replay. A local `.lake/packages` was symlinked to an existing Mathlib v4.32.1 checkout, so no `lake update` or cache download was run.

```
lake build --no-build Mathlib     ->  All targets up-to-date (8654 jobs).
lake build                        ->  Build completed successfully (8669 jobs).   (73 s wall)
lake env lean Audit.lean          ->  exit 0
```

Audit result:
- There are 69 `#print axioms` lines. All 69 report `[propext, Classical.choice, Quot.sound]`; no other axiom set appears.
- `#check` displays the statements of `prime_sum_comparison_sharp`, `prime_sum_comparison_literal`, `titchmarsh_corollary`, `graph_quant8388608` and `graph_quant16777216`.

Source scan: `grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide' lean/` finds nothing. `GoldbachObstruction/Axioms.lean` contains only imports and `#print axioms` commands.

`.lake/` was deleted after the replay.

## Paper

The LaTeX sources come from the manuscript draft of 25 November 2026. Changes made in staging:
- `sec_related.tex`, §12 "Formal verification": three items added.
  - Prop 5.7 and its prime-sum comparison.
  - Cor 5.8 (`cor:titch`), certified with Input ABL as an explicit hypothesis (one exponent A > 2). The item states that ABL, 𝓜(N) and 𝔖(N) ≥ 1 are not formalized.
  - The two-centre twelve-row statements with 1/17 and 1/15.
- `sec_related.tex`, acknowledgement: the draft heading, the editor placeholder and the "[names, if any]" sentence were removed. The AI disclosure text is unchanged.
- `sec_rigidity.tex`: in Remark 7.2(2), "reported … we have not checked those" now points to the new Remark 7.3. Remark 7.3 lists the twelve rows at 2²³ and 2²⁴, the bounds 1/17 and 1/15 with their attainment, and the dual multipliers. The multiplier identities were re-checked in exact rational arithmetic in staging: they give c₁ with absolute sums 17 and 15.

No other mathematics was changed.

```
latexmk -pdf -interaction=nonstopmode obstruction.tex
  -> Output written on obstruction.pdf (29 pages, 514884 bytes)
  -> no undefined or multiply-defined references
```

The log shows two hyperref "Token not allowed in a PDF string" warnings, which come from math in a section title in `sec_barrier.tex`. Auxiliary files were removed.

`obstruction.pdf` SHA-256: `4d78d60d1a2295a7fa25fa3e24cb27391db10693ac33c7ec021dbab43e1b1338`.

Tools: latexmk 4.88 and pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026).

## Checks

Python 3.10.14.

| Command | Runtime | Result |
|---|---|---|
| `python3 -I -B check_finite.py` | 0.9 s | `ALL CHECKS PASSED` (`check_finite.out`) |
| `python3 -I -B check_rows_sharp.py` | 0.4 s | exact minimax 1/10, 1/10, 1/10, 1/17, 1/15 at N = 142590, 143010, 148470, 2²³, 2²⁴; all row, primality, class and divisor assertions pass (`check_rows_sharp.out`) |

`check_rows_sharp.py` uses scipy/HiGHS only to guess the dual and primal certificates. Both certificates are then verified exactly with `Fraction`. No checker was skipped.

## Path and PII scan

The greps for absolute home paths and for the local username, both required by the staging standard, return nothing. A scan for email addresses also returns nothing.

Some Lean module comments cite internal source notes by relative names such as `campaigns/...md`. These were kept so that the Lean files stay byte-identical to the reviewed copy.

## Bibliography check (26 Nov)

All 24 entries in `paper/bib.tex` checked. Sources: arXiv API and abstract pages, Crossref (`api.crossref.org`), zbMATH Open API, publisher tables of contents, author-hosted PDFs. Recompiled with `latexmk -pdf -interaction=nonstopmode` (no errors, no undefined references or citations); auxiliary files removed; `SHA256SUMS` regenerated and checked with `shasum -a 256 -c`.

Corrections:
- Alsetri–Shao: now published, Acta Arith. 218 (2025), 285--295 (Crossref).
- Assing–Blomer–Li: article number 108076 added.
- Selberg, *Lectures on sieves*: page range 65--247 could not be confirmed and was removed (`% unverified` comment in the source).
- Tao 2007: title is "Open question: The parity problem in sieve theory", dated 5 June 2007.
- Tao 2014: date 9 July 2014 added (blog search page).
- Mangerel 2024 (Liouville): published in IMRN 2024, no. 16, 11865--11877 added.
- Huang–Li: published in *Combinatorial and Additive Number Theory IV* (Nathanson, ed.), Springer Proc. Math. Stat., 2021, 323--346 (Crossref, doi:10.1007/978-3-030-67996-5_17).
- Murty–Vatwani: the vague entry is replaced by the work cited as [14] in Huang–Li, "Twin primes and the parity problem", J. Number Theory 180 (2017), 643--659 (Crossref). It is still marked "not read".

Confirmed unchanged: Bombieri 1976 (zbMATH 0422.10042), Chen 1973, Davenport, Davenport 1937, Ford 2005, Ford–Maynard (arXiv only), Friedlander–Iwaniec 1998, *Opera de Cribro*, Granville–Shao, Hoeffding, Iwaniec–Kowalski, Matomäki–Radziwiłł–Tao, Maynard 2016, Tao 254A Notes 4 (21 Jan 2015), Tao 2012 (20 May 2012), Mangerel arXiv:2412.17199 (arXiv only).
In-text locators confirmed: [ABL, Theorem 1.1], [MRT, after Lemma 1.4], [Maynard, (9.17)--(9.18)] (arXiv texts); [Tao254A4, Lemma 17] is the fundamental lemma (blog post); [Davenport, Ch. 28] is "Bombieri's theorem"; [IK, Lemma 6.3] is cited as the fundamental lemma by several published papers (book not seen).

Unverified fields: Selberg page range (removed).

PDF `paper/obstruction.pdf` SHA-256: `07ec79b2540c4bfeb05f85ab9790cab18dbfcbec8e3ee1d5f9ce7c28e711940a`.
