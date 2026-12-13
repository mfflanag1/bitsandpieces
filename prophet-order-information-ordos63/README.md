# Unknown random order against the worst announced order: two readings of ORdős Problem 63

**Maxwell Flanagan · 13 December 2026 · Preprint 1**

[Read the note (PDF)](paper/ordos-63-order-information.pdf) · [LaTeX source](paper/ordos-63-order-information.tex) · [Proof as first written](PROOF.md) · [Two-variable hidden-label bound](anonymous-two-item-sharp/) · [Lean files](lean/) · [Problem 63 in the ORdős catalogue](https://ordos-problems.github.io/problems/random-order-vs-worst-case-known-order.html)

A decision maker may keep one of several independent nonnegative values with known laws. Problem 63 asks whether an unknown uniformly random arrival order can ever be worse than the worst order announced in advance. The catalogue's statement does not say whether the decision maker sees which variable is arriving. The answer depends on it.

**Status.** AI-assisted and not refereed by a human. No priority is claimed. The original course notes that the catalogue cites could not be consulted, so which reading was intended is unresolved.

## What the note proves

| Reading of Problem 63 | Answer |
|---|---|
| **Labels shown.** The decision maker sees the index and the value of each arrival. | Random order is never worse. One threshold rule earns the worst announced-order value against every order, including an order chosen step by step by an adversary who sees the past. No rule guarantees more. |
| **Labels hidden.** The decision maker sees only the value. | Random order can be strictly worse. For $X$ uniform on $\{1,3\}$ and $Y$ uniform on $\{0,1\}$ both announced orders give $2$ and the hidden-label random order gives $15/8$. For two variables with positive worst announced-order value the hidden-label value exceeds $7/8$ of that benchmark, and $7/8$ is the best constant (Theorem 7 of the note, which also treats a biased order). The [separate supplement](anonymous-multi-item-separation/) gives a three-item example with ratio $0.8677833$ and examples for larger sizes. |

Both models occur in the literature. Giambartolomei, Mallmann-Trenn and Saona ([arXiv:2304.04024](https://arxiv.org/abs/2304.04024), §1.4) call them undisclosed (or anonymous) and disclosed (or personalised) random order. Their benchmark is the expected maximum, which is a different comparison.

**Kept separate: two acceptances.** With labels shown and two acceptances allowed, take $A$, $B$, $C$ uniform on $\{4,6\}$, $\{5,7\}$, $\{4,7\}$ and $X=11/2$. The worst announced order gives $95/8$. If an adversary draws the order from $XABC$ and $XBAC$ without announcing it, every policy earns at most $189/16$. This concerns an adversarial order. Under the uniform order the same instance gives $293/24$, which is more than $95/8$, so it is not a counterexample to the two-acceptance version of the question.

## The source of the problem

The catalogue attributes the problem to "Will Ma's Online Resource Allocation course notes, Appendix C, Open Problems about Prophet Inequalities, Problem 6, Equation (C.1)". As accessed on 13 December 2026 the entry gives no link to those notes and no quotation, and is tagged "check-source". The ten lecture files on the author's [public teaching page](https://willma353.github.io/teaching.html) contain no Appendix C. The note therefore works from the catalogue's wording. If the original statement fixes what the decision maker sees, only the matching row above applies. If it differs from the catalogue's paraphrase in another way, neither may apply.

## What Lean checks

The six files in [lean](lean/) use Lean 4.32.2 with a pinned Mathlib and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Laws are finite lists of weighted atoms and expectation is a finite sum.

| Declaration | Statement |
|---|---|
| `ProphetOrder.known_rule_le`, `known_rule_optimal_value` | the announced-order recursion bounds every rule and is attained |
| `ProphetOrder.knownWorst_step_le`, `knownWorst_step_attained` | the recursion for the worst announced-order value |
| `ProphetOrder.labeled_random_history_minimax` | labels shown: the threshold rule guarantees that value against every order chooser, and on some fixed order no policy exceeds it, including policies that randomize and use the whole past |
| `ProphetOrder.labeled_schedule_lottery` | the same guarantee against any finite mixture of order choosers |
| `ProphetOrder.Four.real_worst_known_value` | two acceptances: every announced order gives at least $95/8$, and $XABC$ attains it |
| `ProphetOrder.Four.hidden_first_policy_obstruction` | two acceptances: the average over $XABC$ and $XBAC$ is at most $189/16$ |

Not formalized: laws without finite support, which the written proof covers. The uniform order as a named instance of the mixture theorem. Everything about hidden labels: the example and the two-variable theorem have written proofs and exact checks only. The uniform value $293/24$. The two variants in Remark 4 of the note.

## Reproduce

```sh
shasum -a 256 -c SHA256SUMS
node replay.cjs
python3 check_examples.py
(cd anonymous-two-item-sharp && shasum -a 256 -c SHA256SUMS && node replay.cjs)
(cd anonymous-multi-item-separation && shasum -a 256 -c SHA256SUMS && node replay.cjs)
```

`replay.cjs` needs Node.js and no packages. It prints

```
{
  fixedOrderCases: 24,
  knownWorst: '95/8',
  uniformUnknown: '293/24',
  obliviousUpper: '189/16'
}
```

`check_examples.py` needs Python 3 and no packages. It recomputes the examples with rational arithmetic, tests the labels-shown theorem on 400 random instances, checks the sharp examples of the two-variable hidden-label theorem exactly and tests its bound on about 3,000 random instances, and ends with `ALL CHECKS PASSED`.

The second `replay.cjs` checks the two-variable theorem on a grid of laws at five biases and prints `{ grid: 15680, ruleEnumeration: 2000, sharp: 192 }`.

These are checks of examples and tests. The proofs do not depend on them.

```sh
cd lean
lake exe cache get     # downloads the pinned Mathlib build, about 7 GB on disk
./replay.sh            # checksums, lake build, then leanchecker on each of the six modules
```

This needs [elan](https://github.com/leanprover/elan), which installs Lean 4.32.2 from `lean-toolchain`. `replay.sh` calls `sha256sum`; where that is missing, run `shasum -a 256 -c SHA256SUMS` and the remaining lines of the script by hand. [VERIFICATION.log](lean/VERIFICATION.log) is the recorded output.

```sh
sh paper/build.sh      # pdfLaTeX from TeX Live 2026, three passes
```

The build fixes the PDF timestamp, so the same TeX Live release reproduces the PDF byte for byte.

## Files

| File | Role |
|---|---|
| [paper/](paper/) | the typeset note, its source and build script |
| [PROOF.md](PROOF.md) | the proof as first written, unchanged. Its last paragraph concerns the neighbouring Problem 64 and is not part of the note |
| [anonymous-two-item-sharp/](anonymous-two-item-sharp/) | the two-variable hidden-label bound as first written, with its own replay, checksums and audit note. Added to the folder on 13 December 2026 and included unchanged |
| [replay.cjs](replay.cjs) | exact check of the two-acceptance example |
| [check_examples.py](check_examples.py) | independent exact check of the examples in the paper |
| [anonymous-multi-item-separation/](anonymous-multi-item-separation/) | separate examples beyond two draws with exact checks, outside the Lean proof |
| [lean/](lean/) | Lean 4 project, replay script and recorded log |

## Authorship, AI use and review

Maxwell Flanagan directed the work. It was produced with AI assistance. The [collection README](https://github.com/mfflanag1/bitsandpieces#readme) names the tools used across the collection (Anthropic Claude, OpenAI Codex, Google Gemini); the split for this folder is not recorded here. For this release Claude Code (Anthropic) typeset the note from `PROOF.md` and `anonymous-two-item-sharp/PROOF.md`, rechecked each proof and number, wrote `check_examples.py` and the Lean-scope section against the Lean files, and ran the checks for the original note. OpenAI Codex clarified the positive benchmark condition and checked the separate multi-item supplement. No human specialist has refereed the argument. Corrections and specific objections are welcome via [GitHub issues](https://github.com/mfflanag1/bitsandpieces/issues).

## Licence

Code is under the MIT License ([LICENSE](LICENSE)). Text is under CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
