# Verification (staging replay, 26 Nov 2026)

| Step | Command | Result |
|---|---|---|
| Lean build | `cd lean && lake build` (against pinned Mathlib v4.32.1, prebuilt) | `Build completed successfully (8661 jobs).` (`verification/lean_build.txt`) |
| Axiom audit | `lake env lean Audit.lean` | 6 audited theorems, each `depends on axioms: [propext, Classical.choice, Quot.sound]`; module constant scan: 0 axioms, 0 opaque (`verification/lean_audit.txt`) |
| Source scan | `grep -rnE 'sorry|admit|^axiom|native_decide' lean/GoldbachFormal` | no matches |
| Brute force | `python3 -I -B checks/bruteforce.py` | 936,662 inequality checks, 0 violations, 15 s (`checks/bruteforce_output.txt`) |
| Paper | `latexmk -pdf paper/semiprime_fermat.tex` | 3 pages, no warnings |

Earlier, independent replays of the same Lean sources: a fresh extraction of the original archive built and audited with identical results, and a separate reviewer re-derived the statement-to-source map in `lean/STATEMENTS.md`.

**Not checked by machine:** the literature comparison in §3 of the note, and the claim that the bound is new.

## Bibliography check (26 Nov)

All 5 entries (6 works) checked. Sources: arXiv API and abstract pages, Crossref (`api.crossref.org`), zbMATH Open API, publisher tables of contents, author-hosted PDFs. Recompiled with `latexmk -pdf -interaction=nonstopmode` (no errors, no undefined references or citations); auxiliary files removed; `SHA256SUMS` regenerated and checked with `shasum -a 256 -c`.

Corrections:
- Li–Pomerance: title "Fermat pseudoprimes" and date 28 March 2025 added. Theorems 1 and 3 were read in the author-hosted PDF and match the description.
- Luca–Ralaivaosaona–Jiménez Urroz: volume, issue and article number added, Afrika Mat. 36 (2025), no. 3, Paper No. 118 (zbMATH 1588.11013; the open-access copy at the Deutsche Nationalbibliothek, d-nb.info/1373971983/34, carries the header "Afrika Matematika (2025) 36:118"). Theorem 3.1 (pp. 5–7 of that copy) confirmed: #Q(z) ≪ z^{4/5}/(log z)^{2/5}, where Q(z) is the set of base-2 pseudoprimes n = pq ≤ z. This matches the paper's description and the README. Their Theorem 2.1 is the separate O(z^{8/5}/(log z)^2) bound for balanced moduli. The locator was briefly removed during this check and has been restored.
- Shevelev: titles added. arXiv:0807.1975, "An upper estimate for the overpseudoprime counting function"; its abstract gives x^{3/4}(1+o(1)), which matches the "3/4-type" description. arXiv:1206.0606 is by Shevelev, García-Pulgarín, Velásquez-Soto and Castillo, J. Integer Seq. 15 (2012), Article 12.7.7.
- Sorenson–Webster: issue no. 304 added. **The SW abstract gives B^{2/3+o(1)} as the running time, under a heuristic, of an algorithm that finds all strong pseudoprimes to the first m prime bases up to B.** The paper's item has been reworded to say exactly this: a heuristic running-time bound for a smaller class, not a counting bound.

Confirmed: Granville–Pomerance, Math. Comp. 71 (2002), no. 238, 883--908. §8 (read in the author-hosted copy) contains the criterion that n = (ag+1)(bg+1), with (a,b) = 1, is a base-2 pseudoprime if and only if 2^g ≡ 1 (mod n), and it discusses Galway's conjecture of order x^{1/2}/log^2 x.

Unverified: none.

PDF `paper/semiprime_fermat.pdf` SHA-256: `fe2ea48b0a91b482017145d99fd7e3887e3fcf6c45aa7ac5e2a386a8150492b7`.

### Follow-up (26 Nov): LRJ confirmed against the full text

The open-access full text (CC BY 4.0) was read. **Theorem 3.1** defines Q(z) = {n = pq ≤ z : p, q prime, n a base-2 pseudoprime}, with no size restriction, and proves #Q(z) ≪ z^{4/5}/(log z)^{2/5}. The abstract's last sentence says the same. The z^{8/5}/(log z)² bound is their Theorem 2.1, for balanced moduli z < p < q ≤ 2z. So the note's comparison and its "improves the exponent 4/5" claim are correct. "Thm. 3.1" stays, the `% unverified` remark was removed, and the paper now mentions Theorem 2.1. The Sorenson–Webster item was reworded: theirs is a heuristic running-time exponent, not a counting bound.
