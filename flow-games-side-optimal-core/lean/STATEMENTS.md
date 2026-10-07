# Lean statements (FlowSideOptimal.lean)

Lean 4.32.1 + Mathlib (v4.32.1 tag). Built as module `ResultsWave5.FlowSideOptimal` of a Lake
library; the file needs only `import Mathlib`. No `sorry`, `admit`, `native_decide` or new axioms.
The 4,096-coalition checks use `decide +kernel` (kernel reduction, no extra axiom).
`#print axioms` for every theorem below gives `[propext, Classical.choice, Quot.sound]`
(`sum_source_ideals`: `[propext, Quot.sound]`). Output: `../outputs/lean_axioms.txt`.

Players are `Fin 12`: `0..4` = source arcs `P A G M B` (s → u), `5..11` = sink arcs `Q R D E F L N` (u → t).
Everything is about the real core (`Player → ℝ`); data are natural numbers.

| Lean name | Mathematics (note, Theorem 3.1) |
|---|---|
| `cap` | capacities `(2,12,46,62,75; 6,10,16,22,24,56,62)` |
| `srcCap`, `snkCap`, `v` | `v(K) = min(c(K ∩ sources), c(K ∩ sinks))` |
| `IsFlow K f`, `flowValue f` | an s–t flow in the two-hop network using only arcs of `K` (capacity, zero off `K`, conservation at `u`); its value |
| `v_isGreatest_flowValue` | `v K` is the **maximum** flow value on `K`'s arcs (so the game is derived from the network, not assumed) |
| `v_univ` | `T = v(N) = 196` |
| `Core` | `{x : Σ x = 196, x(K) ≥ v(K) for all K}` |
| `Un`, `Vn`, `Yn`; `U_mem`, `V_mem`, `Y_mem` | the core points `U`, `V` and the all-sink cut allocation `Y` (all 4,096 coalitions checked) |
| `coef`, `wsum`, `cert_bound` | soundness of a dual certificate: if `1_Z(i) + Σ_{K∋i} λ_K = μ` for all `i` and `196μ = b + Σ λ_K v(K)`, then `x(Z) ≤ b` on the core |
| `certP` … `certSrc` | the integer certificates of Table 1 of the note |
| `P_le`, `A_le`, `G_le`, `M_le`, `B_le` | `x_P ≤ 1`, `x_A ≤ 6`, `x_G ≤ 23`, `x_M ≤ 31`, `x_B ≤ 38` on the core |
| `sink_le` | `x_j ≤ c_j` for every sink `j` (certificate: coalition `N ∖ {j}`) |
| `H`, `ideal` | `H = (1,6,23,31,38; 6,10,16,22,24,56,62)` and `IsGreatest {x i : x ∈ Core} (H i)` for every player |
| `sources_le`, `max_sources` | `max_{x∈Core} x(sources) = 98` |
| `sum_source_ideals` | `Σ_{sources} H_i = 99` |
| `AB_le`, `max_AB` | `max_{x∈Core} (x_A + x_B) = 43`, while `H_A + H_B = 44` |
| `no_source_optimal` | no core point has `x_i ≥ H_i` for all five sources |
| `protected_zero` | `U ∈ Core` and `H_i ≤ 3 U_i` for all `i`, so `s_{1/3} = 0` |

**Not formalized.** Theorems 4.1–8.5 of the note (general-n statements; Theorem 4.1's sharp chain is a
family, and a general max-flow game on a DAG would need a max-flow/min-cut development). The
historical/priority statements in Remark 3.2 are not mathematical claims.
