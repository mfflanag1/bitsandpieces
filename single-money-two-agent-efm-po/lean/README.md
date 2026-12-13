# Two agents, one homogeneous money stock: EFM and integral PO in Lean

An exact finite-goods formalization of the separately prepared proof
*Two agents, one stock of money: EFM and integral Pareto optimality for any
number of goods*. The proof addresses the **two-agent case** of the single
homogeneous divisible good question in
[Bei, Li, Liu, Liu and Lu, arXiv:1911.07048, §6](https://arxiv.org/html/1911.07048v3#S6).
The any-good criterion follows
[Nishimura and Sumita, arXiv:2302.13342, Definition 6](https://arxiv.org/pdf/2302.13342v3).
The separate prose and computational replay package is not changed or included.
No priority claim.

## Scope and declarations

- `OneMoney.raw_exists_efm_integral_po`: exactly two agents, any finite
  type of indivisible goods (including empty), arbitrary nonnegative
  additive real values, strictly positive constant rates on a **single**
  shared homogeneous money good, and any nonnegative real stock M. An
  allocation consists of a Finset A and its complement, with money x and
  M−x, 0≤x≤M. Both EFM directions and integral PO hold.
- `OneMoney.raw_ef_exists_iff`: full EF exists exactly when M reaches D,
  the minimum over surplus orientations of max(0,d1,d2), with normalized
  raw envy deficits d_i. `raw_above_threshold` proves full EF plus integral
  PO there. `raw_below_threshold_fixed_endpoint` proves a **single** goods
  partition and cash recipient serve every M below D, not separate witnesses
  for each M. The proof covers M=0 as well.
- `OneMoney.raw_efm_iff_normalized`, `raw_ef_iff_normalized`,
  `raw_po_iff_normalized` prove exact scaling back to the arbitrary
  positive rates. Shares do not change during normalization.
- EFM requires full no-envy if the opposite money share is positive. If it
  is zero, either there is no envy or some one item removal suffices.
  `efm_iff_standard` proves this standard clause equivalent to the compact
  empty-bundle-or-single-deletion implementation on feasible allocations.
- Integral PO quantifies over **every** Finset assignment and feasible real
  cash split. If a rival allocation is weakly better in both utilities, it
  is also weakly worse in both; equivalently no strict Pareto improvement.
  Goods stay indivisible.
- `OneMoney.endpoint_positive_removals` verifies every positively-valued
  opposite-item deletion at the designated endpoint before applying the
  all-stock theorem. `OneMoney.raw_exists_efxm_integral_po` separately
  assumes both agents strictly positively value **each** indivisible
  good and obtains genuine any-item EFXM plus integral PO. The EFXM
  definition quantifies over every opposite item, including zero-valued
  ones if present, but no existence claim for zeros is made at this
  stronger level.

The upper-stock proof maximizes goods welfare over the finite assignments
that admit a cash split weakly improving the initial EF allocation.
The lower-stock proof picks an oriented threshold minimizer with a
tie-break, forbids positive opposite goods worth less than D, and rules
out all possible integral Pareto improvements by the threshold comparison.
No empirical computation, numerical cap, or unproved optimization
subroutine is used. No claim for three or more agents, multiple divisible
goods, nonconstant rates, fractional Pareto optimality, or polynomial time.

## Replay

Use the pinned Lean 4.32.2 toolchain and Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Run `./replay.sh`; a fresh online workspace can run `lake exe cache get`
first. In the recorded clean replay only cached third-party dependencies
were reused. Every local proof module is rebuilt and then separately
kernel-replayed. The printed named axiom checks use only standard Lean axioms.
