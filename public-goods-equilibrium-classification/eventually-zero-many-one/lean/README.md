# Eventually-zero, leading-one public-goods patterns: exact CNF graph reductions in Lean

Private mathematical companion to the finite-one many-one proof, not a
formal complexity dichotomy. It proves both new semantic reductions in
finite simple undirected homogeneous strict public-goods games (unique
Boolean best response T(k) to k active neighbors). The independent prior
graph primitives from the neutral-connector add-on are preserved byte for
byte. Public reference context: [Gilboa, ICALP 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.73)
and [Gilboa–Nisan](https://arxiv.org/abs/2207.04238).

- `actual_cnf_reduction_iff`, `leading_one_not_closed_realizes_CNF`:
  when the finite one set contains zero and fails closure under
  nonnegative differences, extract actual positive b and nonnegative L
  with T(b) different from T(0) and T(L)=T(L+b)=T(0), with b≤r the last
  one. Construct the actual finite simple graph and prove nontrivial
  equilibrium iff the given finite CNF formula is satisfiable.
- `spaced_actual_cnf_iff`, `closed_spacing_at_least_three_realizes_CNF`:
  for the finite difference-closed leading-one support with least positive
  index d≥3, verify the actual extended graph with one private NOR reader
  per clause. The unit center and auxiliary, d−1 private anti-leaves and
  extra NOR reader satisfy the exact forcing equations, and the induced
  CNF equivalence is verified in both directions. `closed_top_arithmetic`
  checks exactly that such difference-closed support is the set of
  multiples of its least positive index up to its last one r.

The source formula consists of finite positive/negative incidence
predicates for variables versus a **nonempty** clause type. Clause size
is unrestricted and multiplicities are irrelevant to OR; a clause may
contain both polarities. Source assignments are Boolean; an empty clause
is unsatisfiable as usual. In both constructions main and complement
rails are independent b- and Q-sized blocks of false twins, Q>r. The Q
complement readers can all be connected to the clause centers using the
negative literal, rather than only a designated reader: the centers
always play zero, and the OR check only needs positivity. Clause centers,
auxiliary blocks, private anti-leaves and fixed-one readers are actual
finite graph vertices with explicit edges and weights realized by the
existing false-twin correspondence. In the spaced case NOR readers are
unit vertices. No weighted game behavior is assumed as a substitute for
the final unweighted graph theorem.

Not formalized: an encoded polynomial-time reduction, bounded degree,
complexity membership/classification, the leading-zero literature case,
or the previously known difference-closed spacing-two case. The
companion prose covers those where applicable; no new literature
priority claim is implied here.

Lean 4.32.2, Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
On a networked setup use `lake exe cache get`, then `./replay.sh`.
The recorded fresh isolated build used the exact pinned dependency
cache, all checksums, and one kernel recheck per Lean module.
