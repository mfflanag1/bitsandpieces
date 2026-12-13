# Prophet ordering information: labeled rank one and an oblivious rank-two separation

Lean companion to the Bits and Pieces research note *Prophet ordering
information: exact labeled and anonymous distinctions*. Relevant source:
[ORdős #63, Random Order vs Worst-Case Known Order](https://ordos-problems.github.io/problems/random-order-vs-worst-case-known-order.html).
That registry question is single choice, uniformly random unknown order versus
worst fixed known order; visibility of labels is not explicit in the rendered
statement. The verified propositions specify visibility and order models
directly. No priority or closure claim for an unspecified model.

## Labeled rank one

Each unexposed label has its original independent nonnegative finite-support
law, with real values and real probability weights. A causal order chooses a
remaining label before taking its fresh draw from that fixed law. The next
label may be chosen from the entire past observation path; the code does not
allow the adversary to condition the law on unexposed values. The taker sees
both the label and the current value and may take at most one item.

- `known_rule_optimal_value`: announced-order Bellman recursion is exact,
  including against all known-order acceptance rules using past values.
- `knownWorst_step_attained`: the worst announced-order value W obeys the
  exact scalar minimum recursion, with both the inequality for each first
  label and attainment by some first label.
- `labeled_random_history_minimax`: one deterministic labeled threshold
  (accept x when x >= W(remaining after i)) guarantees W against all
  causal schedules. Conversely, a fixed minimizing announced order bounds
  every real-probability policy using the full observed label/value history.
- `labeled_schedule_lottery`: the same threshold guarantee survives every
  independently sampled finite lottery of causal schedules. This includes
  the uniform lottery over fixed orders. It does not assume label anonymity.

The executable expectation is a finite weighted sum, not a formal abstract
measure-theory proof for arbitrary integrable laws. The companion prose covers
the general integrable labeled theorem. No anonymous theorem is packaged.

## Four-item rank two: different order model

A and B and C have independent equal-probability pairs {4,6}, {5,7}, {4,7};
X=11/2 is deterministic. The cap is two. `cap_rule_optimal_value` and
`real_rule_le` handle announced suffixes, allowing the full previously
observed history and arbitrary real action probabilities in the latter.
`Four.all_24_lower` checks every permutation using the kernel and an exact
rational computation, and `Four.real_worst_known_value` certifies 95/8,
attained by XABC. Suffixes ABC and BAC have exact capacity vector entries.

`Four.hidden_first_policy_obstruction` gives the taker exactly the same
first observation (label X, value 11/2) in both fixed orders XABC and XBAC,
forcing a common first behavioral probability. Even if it learns the full
suffix order after committing to the first decision, and may use any real
behavioral probabilities in the remaining rounds, its mean over those two
fixed orders is at most 189/16. At least one of those orders does that much
harm or worse for every policy. The bound is below the least announced-order
optimum. The adversary here is **oblivious**, not uniform over 24 orders.
There is no larger-uniform-order or other feasibility-system claim.

## Reproduce

Run `./replay.sh` against Lean 4.32.2 and Mathlib
905b95818eb32af7874a58b427f50c1711a5e96c. A fresh networked workspace can fetch
compiled dependencies with `lake exe cache get`. The recorded clean replay
reused only pinned third-party dependencies, built all local modules, and
then kernel-replayed each independently of the build. The exact finite
checks use `decide +kernel`, not `native_decide`.

`VERIFICATION.log` is the recorded replay. Its `README.md: OK` line refers to
the earlier wording of this file, whose first line was edited for the
preprint release. No Lean source changed.
