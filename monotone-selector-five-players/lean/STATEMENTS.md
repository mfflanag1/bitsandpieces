# Lean statements (PaddingHC.lean): Theorem A of the note, for every n ≥ 4

Lean 4.32.1 + Mathlib (v4.32.1). Built in a Lake library named `ResultsCoop`; the file needs only
`import Mathlib`. No `sorry`, `admit`, `native_decide` or new axioms.
`#print axioms theoremA`: `[propext, Classical.choice, Quot.sound]`.

Players are `Fin n` with `hn : 4 ≤ n`; `p hn k _` is Lean index `k` = paper player `k+1`.
The paper's raises `w_2`, `w_4` are `w hn 1 _` and `w hn 3 _`.

| Lean name | Mathematics |
|---|---|
| `Core`, `Exact`, `TotallyBalanced` | core; exactness; every subgame `w|_U`, `U ≠ ∅`, has a core point |
| `h` | Housman–Clark game: `h(i)=0`, `h(12)=h(34)=0`, cross pairs 1, triples 1, `h(1234)=2` |
| `v hn` | `v(S) = h(S ∩ {1,2,3,4})`, other players null |
| `R hn l _`, `w hn l _` | `R_l = N ∖ {l}`; `w_l = v + 1_{R_l}` |
| `seg hn a` | `x_a = (a, a, 1−a, 1−a, 0, …, 0)`; `seg_mem_core`: `x_a ∈ C(v)` for `a ∈ [0,1]` |
| `v_exact` | `v` is exact (Theorem A(1), exactness part) |
| `w2_tb`, `w4_tb` | `w_2`, `w_4` are totally balanced (Theorem A(3)) |
| `w2_not_exact`, `w4_not_exact` | `w_2`, `w_4` are not exact (Theorem A(3)) |
| `raises_are_single` | `w_2`, `w_4` differ from `v` only at `R_2`, `R_4`, by `+1`; player 1 ∈ `R_2`, player 3 ∈ `R_4` |
| `no_monotone_points` | no `x ∈ C(v)`, `y ∈ C(w_2)`, `z ∈ C(w_4)` with `x_1 ≤ y_1` and `x_3 ≤ z_3` |
| `no_monotone_selection` | for any class `D ∋ v, w_2, w_4` and any core selection `σ` on `D`, `σ` violates one-coalition monotonicity on one of the two raises (Theorem A(4)) |
| `theoremA` | the conjunction of the above |

Not formalized: the explicit description `C(v) = {x_a : a ∈ [0,1]}` and `C(w_l) = {p_l}` (only the
inequalities needed for (3) and (4) are proved), and the raises `w_1`, `w_3` (symmetric; not used).
Theorems B, C, C* are not formalized.
