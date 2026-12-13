# Erdős Problem 25: natural density under bounded earlier compatible gcd diversity

**Maxwell Flanagan · 13 December 2026 · Preprint 1 · partial progress**

[Read the note (PDF)](paper/erdos-25-earlier-gcds.pdf) · [LaTeX source](paper/erdos-25-earlier-gcds.tex) · [Proof as first written](THEOREM.md) · [Lean files](lean-density/) · [Erdős problem 25](https://www.erdosproblems.com/25)

Take congruences $a_i \bmod q_i$, each acting only on integers $n\ge q_i$, and let $A$ be the set of positive integers that avoid all of them. Erdős asked whether $A$ must have a logarithmic density. The result here is a sufficient condition. List the congruences in some order. Call two of them compatible if they have a common solution. Suppose each congruence meets at most $K$ distinct values of $\gcd(q_i,q_j)>1$ among the **earlier** congruences compatible with it, for one fixed $K$. Then $A$ has a natural density, hence a logarithmic density, equal to one minus the periodic footprint of the congruences.

**Status.** This is partial progress. It is not a solution of Erdős Problem 25, which remains open. The work is AI-assisted and has not been refereed by a human. No priority is claimed.

## How it compares

The gcd values and the number of prime factors of the moduli may be unbounded. Only the number of distinct earlier compatible gcds per congruence is bounded.

- **Pairwise coprime moduli** ([Chojecki's note](https://www.ulam.ai/research/erdos25.pdf)) are the case $K=0$.
- **Bounded pairwise gcds**, $\gcd(q_i,q_j)\le G$ (the July 2026 [working report](https://erdosproblemaday.com/report/25) of Erdős Problem a Day), give $K\le G-1$. That report also computes the density explicitly, which this note does not.
- **Bounded $\Omega(q_i)\le r$** (the public [bounded prime rank page](https://erdosproblems.ai/wiki/research/erdos_25/bounded_prime_rank)) gives $K\le 2^r-1$.
- **Not contained:** the summable case, and the later results recorded on the same wiki for moduli with a bounded number of primes of exponent exactly one ([claim page](https://erdosproblems.ai/wiki/problems/integer_sequences/E0025/claims/2026_10_19_plasma_ai)). The moduli $2^e p$ satisfy that condition and violate ours in every order. The two conditions are logically independent.

**Separating example.** Take pairwise coprime squarefree $c_i$ with $i$ prime factors, and moduli $c_i p$ with residue $b$ for $p$ in disjoint prime sets $P_{i,b}$ of divergent reciprocal sum, $0\le b<i$. Every congruence meets only the gcd $c_i$, so $K=1$. The gcd values are unbounded, the moduli are not coprime, $\Omega$ is unbounded and the reciprocals diverge. Section 2 of the note gives the details.

The method follows the bounded prime rank development: first-hit assignment, a second moment on the profinite integers, a zero–one law for rough moduli and affine contraction. What is specific here is that each compatible pair is charged to its later row, and that the anchors of the descent form an initial segment of the list.

## What Lean checks

The ten files in [lean-density](lean-density/) prove, with Lean 4.32.2 and a pinned Mathlib and using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`:

| Declaration | Statement |
|---|---|
| `EarlierGCD.finite_bounds`, `uniform_cutoff_bound` | the uniform finite bound, Lemma 5 of the note |
| `EarlierGCD.uniform_approximation` | finite approximation of the deleted set, uniformly in the cutoff |
| `EarlierGCD.ordered_gcd_natural_density` | the deleted set has natural density $\beta_{\rm fin}$ |
| `EarlierGCD.ordered_gcd_complement_natural_density` | $A$ has natural density $1-\beta_{\rm fin}$ |
| `EarlierGCD.natural_density_implies_log_density` | natural density implies logarithmic density, for any set |
| `EarlierGCD.ordered_gcd_complement_log_density` | $A$ has logarithmic density $1-\beta_{\rm fin}$ |

The input is two functions $q,a:\mathbb N\to\mathbb N$ with positive $q_i$, any index set, the index order, and the bound $K$. Residues need not be reduced and pairs need not be distinct.

**The footprint in Lean is finite.** For a finite set $S$ of indices, let $\rho(S)$ be the proportion of residues modulo $\prod_{i\in S}q_i$ lying in some class $a_i \bmod q_i$, $i\in S$. Then $\beta_{\rm fin}=\sup_S\rho(S)$. The identification of $\beta_{\rm fin}$ with the Haar measure of the union of the classes in the profinite integers is standard and is **not** formalized. The comparison with earlier results and the examples are not formalized either. The Lean proof replaces the zero–one law by a finite Chinese remainder computation.

## Reproduce

```sh
shasum -a 256 -c SHA256SUMS
node verify.cjs        # compare with EXPECTED-VERIFY.txt
node independent.cjs   # compare with EXPECTED-INDEPENDENT.txt
```

The scripts need Node.js and no packages. They are finite regression checks on small families. The theorem does not depend on them.

```sh
cd lean-density
lake exe cache get     # downloads the pinned Mathlib build, about 7 GB on disk
./replay.sh            # checksums, lake build, then leanchecker on each of the ten modules
```

This needs [elan](https://github.com/leanprover/elan), which installs Lean 4.32.2 from `lean-toolchain`. `replay.sh` calls `sha256sum`; where that is missing, run `shasum -a 256 -c SHA256SUMS` and the remaining lines of the script by hand. After the download the replay takes about two minutes. [VERIFICATION.log](lean-density/VERIFICATION.log) is the recorded output.

```sh
sh paper/build.sh      # pdfLaTeX from TeX Live 2026, three passes
```

The build fixes the PDF timestamp, so the same TeX Live release reproduces the PDF byte for byte.

## Files

| File | Role |
|---|---|
| [paper/](paper/) | the typeset note, its source and build script |
| [THEOREM.md](THEOREM.md) | the proof as first written, unchanged; the Lean README pins its Git blob |
| [INDEPENDENT-REVIEW.md](INDEPENDENT-REVIEW.md) | a second check of the ordered argument made during preparation, not an external referee report |
| [verify.cjs](verify.cjs), [independent.cjs](independent.cjs) | exact finite checks, with expected outputs |
| [lean-density/](lean-density/) | Lean 4 project, replay script and recorded log |

## Authorship, AI use and review

Maxwell Flanagan directed the work. It was produced with AI assistance. The [collection README](https://github.com/mfflanag1/bitsandpieces#readme) names the tools used across the collection (Anthropic Claude, OpenAI Codex, Google Gemini); the split for this folder is not recorded here. For this release Claude Code (Anthropic) typeset the note from `THEOREM.md`, wrote its comparison and Lean-scope sections against the cited sources and the Lean files, and replayed every check above. `INDEPENDENT-REVIEW.md` records a second check made during preparation, not an external referee report. OpenAI Codex clarified the counting condition and added the summable example in Remark 4. No human specialist has refereed the argument. Corrections and specific objections are welcome via [GitHub issues](https://github.com/mfflanag1/bitsandpieces/issues).

## Licence

Code is under the MIT License ([LICENSE](LICENSE)). Text is under CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
