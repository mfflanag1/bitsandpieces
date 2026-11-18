# Five agents and at most eighteen bi-valued chores

**Bounded existence result.** Let five agents have positive additive chore costs from one common palette {1,r}, with r≥1. Every instance with at most 18 chores has a complete EFX allocation. In particular, a counterexample with exactly five agents requires at least 19 chores.

## Finite evidence

Fix the five agent labels. A chore is specified by the subset of agents who pay 1 for it. An unrestricted chore has 32 possible subsets. There are 26 subsets of size at most three. Repeated chores are allowed. The table counts multisets of chore types before identifying relabelings of the agents.

| Chores | Chore types searched in this census | Type multisets | Representatives checked |
|---:|---|---:|---:|
| 11 | All 32 | 4,280,561,376 | 41,015,846 |
| 12 | All 32 | 15,338,678,264 | 143,665,037 |
| 13 | All 32 | 51,915,526,432 | 477,967,750 |
| 14 | All 32 | 166,871,334,960 | 1,516,219,286 |
| 15 | All 26 with at most three cheap observers | 40,225,345,056 | 373,434,334 |
| 16 | All 26 with at most three cheap observers | 103,077,446,706 | 949,707,422 |
| 17 | All 26 with at most three cheap observers | 254,661,927,156 | 2,332,495,507 |
| 18 | All 26 with at most three cheap observers | 608,359,048,206 | 5,546,452,388 |

The eight disjoint rows total 1,244,729,868,156 type multisets. For an alphabet of size s the row total must be binomial(m+s−1,m). Independent checkers partitioned the sets of used types into disjoint agent-permutation orbits, traversed every positive multiplicity composition on representative supports, and checked actual allocations. Each held item was removed in turn for every directed comparison. Because each comparison is affine in r, checking both endpoints certifies each closed interval. On the final unbounded interval the check includes the slope. The interval witnesses together cover all real r≥2. The support-size selector proofs certify finite exhaustion after the witness checks justify the exclusions. [All-domain audit and artifact hashes](logs/FINAL_COVERAGE.json) · [Unrestricted census](g2cover/UNRESTRICTED.json) · [15 chores](logs/g2_b15_manifest.json) · [16 chores](logs/g2_b16_manifest.json) · [17 chores](logs/g2_b17_manifest.json) · [18 chores](logs/g2_b18_manifest.json)

## Extension to every cheap set

For 1≤r≤2, use the all-agent result in He–Tao §5, with the identical-cost case at r=1 also following by splitting the chores evenly. Hence fix r>2. For at most ten chores, KMS Theorem 3.1 gives EFX for arbitrary additive costs. The first four rows of the table cover 11 through 14 chores. [He–Tao, §5](https://arxiv.org/html/2606.08872v2#S5) · [Kobayashi, Mahara and Sakamoto, Theorem 3.1](https://arxiv.org/pdf/2305.04168v1#page=7)

Proceed by induction on the number of chores from 15 through 18. If every chore is cheap for at most three agents, apply the corresponding row of the restricted census. Otherwise remove a chore that costs 1 to at least four agents. By induction, the remaining instance has an EFX allocation. Its bundles and their owners give a perfect matching in the EFX graph. Relabel agents so that the possible exceptional observer is last. The removed chore is weakly cheapest relative to all allocated chores for each of the other four agents. KMS Lemma 4.2 inserts it into one bundle and preserves the existence of a perfect EFX matching. Assign the resulting bundles according to that matching. This gives EFX at the original ratio and chore count. The observer who is exceptional may change at successive insertions. [KMS, Lemma 4.2 and Observation 2.3](https://arxiv.org/pdf/2305.04168v1#page=10)

A direct implementation tested 7,799 insertions in 1,024 five-agent profiles. It reassigned bundles in 2,072 steps, and every step passed a literal EFX check. This exercises the reconstruction used in the deduction. [Insertion replay](logs/g2_lift_check.json)

## Scope

The existence statement allows the allocation to depend on the ratio. The diagnostic includes a fourteen-chore profile with five distinct agent rows for which a single allocation cannot work at both r=2 and r=15, while pointwise existence holds throughout. (Diagnostic and certificates: campaign file `g2uniform_result.md`, not included here.)

For every n≥5, these results also give existence with at most twelve chores. The five-agent case follows above, and for n≥6 twelve chores satisfy m≤2n. At thirteen chores, the remaining possible agent count for a counterexample is six. The two-agent-type six-agent census additionally requires such an instance to have at least three distinct cost rows. [Six- and seven-agent results](../two_type_census_n6_n7/original/G2D_RESULT.md)
