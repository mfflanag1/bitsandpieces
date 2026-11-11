# Verification record

Replayed in staging on 26 November 2026. Tools: pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026), Latexmk 4.88, Python 3.10.14. Nothing was pushed or published.

## Paper

```
cd paper
latexmk -C && latexmk -pdf -interaction=nonstopmode -halt-on-error structured_prime_summands.tex
```

Exit 0. 28 pages. No errors, no undefined references or citations, no LaTeX or package warnings. One overfull box of 0.40pt (main text). Auxiliary files were then removed with `latexmk -c`.

Changes from the source working draft (9–11 November 2026; sha256 of the source `.tex` at copy time is not recorded here, since the source is outside this folder):

- author line, date and status box (AI disclosure, no AI authors);
- pointers from inputs (GS6) and (GS8), from Proposition 5.2(b) item 1 and from §8 to the new appendices;
- §8: the 26 November literature check and the review record;
- Appendix A (`appendix_prop83.tex`): a proof of Green–Sawhney Proposition 8.3;
- Appendices B and C (`appendix_inputs.tex`): open questions Q2 and Q4, and a weak form of GS Lemma C.3;
- new bibliography entries for the appendices.

No mathematical text of §§1–7 was changed.

## Checkers

```
cd checks
python3 -I -B squarefree_local_verify.py   > outputs/squarefree_local_verify.out
python3 -I -B q3_density_check.py          > outputs/q3_density_check.out
python3 -I -B appendix_constants_check.py  > outputs/appendix_constants_check.out
```

| Checker | Exit | Result |
|---|---|---|
| `squarefree_local_verify.py` | 0 | 18959 checks; payload_sha256 = f6dfd0949d6e892ef6b59413b7d6cd94be396949f7e459bcc3f5ac686a1edb3d, the same value as in the source review record of 27 October 2026 |
| `q3_density_check.py` | 0 | `mismatches: 0` (n ∈ {4, 6}, 3 ≤ p < 200; q-condition 5 ≤ p < 60) |
| `appendix_constants_check.py` | 0 | `15 checks, 0 failures` |

`q3_density_check.py` originally imported `primerange` and `jacobi_symbol` from sympy. In this copy they are replaced by standard-library equivalents; the logic is unchanged. `appendix_constants_check.py` is new: it re-checks, in exact rational arithmetic, the numerical inequalities of the constant chases in Lemmas A.6, A.7, A.8, A.10 and Appendix C. The checkers test finite local algebra and arithmetic only, not the analytic arguments.

## Reviews of the new appendices

- **Self-review** (Appendix A.6), by the model that wrote Appendix A. It found and fixed during drafting: a missing zero-free region for ζ_K (now Lemma A.7), a range of ordinates left uncovered between Cases 2 and 3 of Lemma A.6, and an invalid bound near the exceptional zero in the contour argument.
- **Fresh-model referee read** (a separate Claude subagent, given only Appendix A and the Green–Sawhney source text, told to form its view before reading the self-review). Verdict: complete, with minor fixes. No fatal points, no gaps. Seven minor points:
  1. δ ≤ 1/2 in Lemma A.9;
  2. the weights of the 1/s terms in Lemma A.7;
  3. the constant π in (H3);
  4. wording on where β lies relative to the contour;
  5. a horizontal-edge bound weaker than necessary;
  6. three standard facts not named among the inputs;
  7. α ≠ 0 in Lemma A.2.

  All seven were corrected (point 5 by tightening the horizontal-edge bound to O(X/T_0)). The reader did not check the literature claims in the status paragraph, or the closing remark on how the main text uses the theorem.
- **That remark, checked by the drafting model against the main text.** Proposition 5.2(a) applies (GS6) at scale X with modulus norm exp(O_d(L^(1/10) log L)). Proposition 5.2(b) applies it with modulus norm exp(O_{A,b}(L^(1/10) log L)) (item 1) and frequency at most L^(A+4) (item 2), separately at each cutoff Y ∈ [X/5, X], with its own exceptional character (item 3). Item 3 uses only that the constant in (8.3) does not depend on Y. All of these are inside the range of Theorem A.1, since exp(√log Y) ≥ exp(√log(X/5)). The remark is accurate.
- Appendices B and C were checked against the source text by the drafting model only.

None of this is a human specialist's review.

## Hygiene

Searches for absolute home-directory paths, for the local user name and for e-mail address patterns return nothing (the exact commands are given in the staging standard). There are no third-party PDFs.

## Hashes

`SHA256SUMS` covers every file except itself and was generated last with `shasum -a 256`.

## Bibliography check (26 Nov)

All 27 entries checked, together with the locators in `paper/appendix_prop83.tex` and `paper/appendix_inputs.tex`. Sources: arXiv API and abstract pages, Crossref (`api.crossref.org`), zbMATH Open API, publisher tables of contents, author-hosted PDFs. Recompiled with `latexmk -pdf -interaction=nonstopmode` (no errors, no undefined references or citations); auxiliary files removed; `SHA256SUMS` regenerated and checked with `shasum -a 256 -c`.

Corrections:
- Green, *Classical analytic theory of Hecke Größencharaktere*: it is reference [15] in arXiv:2410.04189v3, not [20].
- Halberstam–Richert: place "London" added. Dudek: issue no. 1 added. Matomäki 2008: issue no. 5 added. Montgomery–Vaughan 2007: series "Cambridge Studies in Advanced Mathematics 97" added.
- Appendix (H1): `[IK, §§3.8, 5.10]` changed to `[IK, §3.8]`. GS v3 cites [IK, Section 3.8] for Größencharaktere; §5.10 could not be confirmed from an accessible source.
- Appendix (H4): `[MV07, Theorem 1.7]` changed to `[MV07]` with no number, because the theorem number could not be confirmed. The CUP table of contents confirms only that §1.2 is "Analytic properties of Dirichlet series".
- The appendix sentence saying that the citation numbers were "written from memory" now states what was checked.

Confirmed:
- [Neu, Ch. VII, §§6--8]: §6 Hecke characters, §7 Theta series, §8 Hecke L-series (published table of contents).
- [Dav, Ch. 11] "Integral functions of order 1"; [Dav, Ch. 17] "The explicit formula for ψ(x)" (truncated Perron lemma); [Dav, Chs. 12--21] (zero-free regions to Siegel's theorem); [Dav, Ch. 25] (Springer chapter metadata).
- [HR, Ch. 3] Selberg's upper bound method (zbMATH review). [Vau, Ch. 3] "Goldbach's problems" (CUP chapter metadata). [FL, Theorem 2] (Integers PDF).
- [May20, Lemma 4.5], proved by [Wei83, Theorem 1.9] (arXiv:1507.05080). GS's citations of [IK, Theorem 5.13], Mitsui and Fogels (GS v3 text).
- arXiv metadata of Banks, Kai (v3, 8 Sep 2026), Green–Sawhney (v3, 6 June 2026), Grimmelt–Teräväinen, Kerr, Li–Liu and B. Liu. The Hexagon page of Green's preprint (v2, 17 Oct 2026). Both OpenAI preprints in github.com/openai/math, dated 30 Sep 2026 and 1 Oct 2026.
- Journal data: Hecke 1920, Rademacher 1959, Weiss 1983, Estermann 1931, Maynard 2020, Montgomery–Vaughan 1975, Teräväinen 2018, Neukirch, Vaughan, Iwaniec–Kowalski and Davenport.

Unverified: [IK, §5.10] (removed) and [MV07, Theorem 1.7] (number removed), both from (H1)/(H4) above. Rad59 is cited without a theorem number; the quoted form was not checked against the paper.

PDF `paper/structured_prime_summands.pdf` SHA-256: `1516287f077e1785f28d9841a76454a3fb721bee34b4ffb5dab4aa875860f07b`.
