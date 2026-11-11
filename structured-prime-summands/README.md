# Primes x² + ny² with x, y prime as summands in binary additive problems

Author: Maxwell Flanagan

Green and Sawhney (arXiv:2410.04189, accepted in Acta Mathematica) proved an asymptotic formula for primes of the form x² + ny² with x and y prime, for n ≡ 0, 4 (mod 6). This folder derives two consequences for binary additive problems. Put n(H) = 6 if H ≡ 2 (mod 3) and n(H) = 4 otherwise.

## Results

Numbers are those of `paper/structured_prime_summands.pdf`.

- **Theorem 1.1 (almost all even integers).** For every A > 0 and all large N, at most N/(log N)^A even H in (N, 2N] cannot be written as H = p + x² + n(H)y² with p, x, y and x² + n(H)y² all prime.
- **Theorem 1.2 (squarefree complements).** Uniformly for even H in [X, 2X], the sum of log x · log y over primes x, y with r = x² + 4y² ≤ X prime and H − r squarefree is (π κ₄/8) C_sf(H) X/log X + o(X/log X), with an explicit Euler product C_sf(H) ≥ 2/5.
- **Corollary 1.3.** Every large even H is r + s with r = x² + 4y², all of r, x, y prime, and s > 1 squarefree, in at least (π κ₄/5 − o(1)) H/log³H ways.

All constants are ineffective. Nothing here proves the binary Goldbach conjecture.

## Status

There is no Lean formalization for this folder.

| Category | Statement | Where |
|---|---|---|
| Lean-certified | none | |
| Written proof only | Theorems 1.1, 1.2, Corollary 1.3, given the published or accepted inputs listed in the next row | manuscript §§2–7 |
| Written proof only | Green–Sawhney Proposition 8.3 (prime ideal theorem for Größencharaktere, uniform in modulus and frequency up to exp(√log X), with at most one exceptional quadratic character and Siegel's bound). The source proves it only in sketch. A complete proof from classical facts (Hecke's functional equation, Hadamard, Stirling, Perron, Landau, Phragmén–Lindelöf) is given here. It was written and refereed only by AI systems. | Appendix A |
| Written proof only | Green–Sawhney Lemma C.3 (proved in the source by "routine generalisation") is used only in a weaker form, proved here from Selberg's sieve | Appendix C |
| Written proof only | Q2: GS Lemma 3.2 holds for every fixed A (only the threshold X₀ grows); Q4: the class-number-two case n = 6 of the character expansion | Appendix B |
| Inherited, not re-checked | Green–Sawhney Propositions 4.2–4.4 (their Sections 5–7 and Appendix B; Proposition 4.4 is ineffective), Theorem 1.1, Lemmas 2.1, 3.2, 3.3, 4.6, 8.4, D.4. Their paper is accepted in Acta Math. but was read here only by AI systems. Siegel–Walfisz and Davenport's bound for prime exponential sums. | manuscript §2 |
| Conditional / not proved | A power saving in Theorem 1.1; effective constants; a prime second summand at every large H; binary Goldbach | not claimed |

So the main condition of the earlier drafts, GS Proposition 8.3, is removed by a written proof. The results are now conditional only on published or accepted theorems, plus the correctness of this folder's own written proofs, none of which a human specialist has checked.

### Step 1: is there a published proof of GS Proposition 8.3?

Searched on 26 November 2026 (public sources only):

- arXiv:2410.04189, version history: v1 (5 Oct 2024), v2 (12 Oct 2024), v3 (6 Jun 2026, comment "accepted for publication in Acta Math."). In v3 Proposition 8.3 is still proved by "Sketch", which ends: "the first-named author is preparing an expository document [20] with a complete proof"; [20] is "B. Green, Classical analytic theory of Hecke Größencharaktere, expository paper, in preparation".
- arXiv author listings of B. Green (93 entries) and M. Sawhney (90 entries), latest entries July 2026 and April 2026: no paper on Hecke characters, Größencharaktere, Gaussian primes or a sequel to 2410.04189.
- B. Green's web pages (preprints, notes): no such exposition.
- J. Maynard, Primes represented by incomplete norm forms, Forum Math. Pi 8 (2020), Lemma 4.5, which the source calls an "essentially identical statement": it is stated with a weaker zero-free region and proved there only by "See [Weiss, Theorem 1.9]" (Weiss, J. Reine Angew. Math. 338 (1983)). Whether Weiss covers characters of infinite order was not checked (paywalled).
- W. Kai, arXiv:2209.11816v3 (2026), a related prime ideal theorem with Siegel zeros: not refereed, cites Iwaniec–Kowalski for its inputs, and states its zero-free region without dependence on the frequency.

Outcome: no complete published proof was found, so Appendix A supplies one.

## Review history

All review is by AI systems:

- the November 2026 consolidation, a fresh-model read of the draft (one gap, written out; twelve minor points, fixed), and a self-read by the drafting model;
- for Appendix A, an adversarial self-review by the model that wrote it (Appendix A.6) and a fresh-model referee read (see VERIFICATION.md).

The working notes behind these reads are in the author's archive and are not included here.

## Prior work

The manuscript's literature paragraph (§8) records a search of 9 and 11 November 2026 (arXiv metadata, OpenAlex, Crossref, zbMATH, works citing Green–Sawhney, the authors' pages), repeated for the authors' pages and arXiv listings on 26 November 2026. That search did not find statements of Theorem 1.1, Theorem 1.2, the frequency-uniform transfer (Corollary 3.4) or the model in progressions (Proposition 5.2(b)). It did not include Google Scholar or MathSciNet. A specialist may regard the results as routine corollaries of Green–Sawhney. Closest known work: Estermann, Dudek and Francis–Lee (prime plus squarefree), Matomäki and Teräväinen (primes k² + l² + 1 in binary problems), Grimmelt–Teräväinen (Chen primes), Montgomery–Vaughan (the classical Goldbach exceptional set).

## Contents

- `paper/`: `structured_prime_summands.tex` (main text), `appendix_prop83.tex` (Appendix A), `appendix_inputs.tex` (Appendices B, C), and the compiled `structured_prime_summands.pdf` (28 pages). This is a staging copy of the November 2026 working draft with the author line, status box, appendices and bibliography updated. The earlier companion draft on squarefree complements is consolidated as §7 and is not shipped separately.
- `checks/`: three exact checkers (Python standard library) and their outputs in `checks/outputs/`:
  - `squarefree_local_verify.py`: the local factors ρ_p(H) of Theorem 1.2 for p ≤ 31, by direct enumeration modulo p and p²;
  - `q3_density_check.py`: the principal density of Proposition 5.2(b), item 4, against GS (8.31) summed with Möbius weights, for n ∈ {4, 6} and 3 ≤ p < 200;
  - `appendix_constants_check.py`: the numerical inequalities in the constant chases of Appendices A and C.
- `VERIFICATION.md`: what was replayed for this folder, with commands, outputs and hashes.
- `LICENSE`, `SHA256SUMS`.

## How to verify

```
cd paper && latexmk -pdf structured_prime_summands.tex
cd ../checks && for f in *.py; do python3 -I -B "$f"; done
shasum -a 256 -c SHA256SUMS   # from the folder root
```

The checkers test finite local algebra and arithmetic only. They do not test the analytic arguments.

## AI disclosure

Produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which drafted the proofs and the checkers. All review to date is by AI systems; no human specialist has refereed this work. There is no Lean formalization, and the written proofs are not machine-checked.

## Licence

Code: MIT. Text and figures: CC BY 4.0. See `LICENSE`.
