# Lean statements: the earlier seven-player file (`CarrierThreshold/Carrier.lean`)

This is the first certified file (seven players only). It is now one module of the
`CarrierThreshold` library, unchanged except for its module path; `STATEMENTS.md` covers the
rest. Items (ii) and (iii) of "Not formalized" below are now done in `CarrierSkel/`
(`carrier_fails_ge_seven` for every `n ≥ 7`; `carrier_ineq_le_six` for Theorem 1). Item (i),
Lmin, is still not formalized.

Lean 4.32.1 + Mathlib (v4.32.1 tag). The file needs only `import Mathlib`. No `sorry`, `admit`, `native_decide` or new axioms.
`#print axioms` for every theorem below: `[propext, Classical.choice, Quot.sound]`.

Players are `Fin 7`; paper player `i` is Lean index `i-1`. `S = {0,1,2}` (paper `{1,2,3}`), `P = Sᶜ`.

| Lean name | Mathematics |
|---|---|
| `Core w`, `Exact w` | core of a game `w : Finset (Fin n) → ℝ`; exactness (every coalition tight at a core point) |
| `slack w ψ T` | `ψ(T) − w(T)` |
| `carrierDiffs w ψ S` | set of carrier differences `slack(P∪C) − slack(C)`, `C` nonempty proper in `S`; `γ_S(ψ)` = its least element |
| `etaSet w ψ S` | `{x(S) − ψ(S) : x ∈ Core w, x ≥ ψ on S}`; `η_S(ψ)` = its greatest element |
| `a`, `b`, `v`, `vR` | generators `a=(-3,1,3,-1,2,-1,-1)`, `b=(3,-2,0,-1,-1,-1,2)`; `v(T)=min{0,a(T),b(T)}` over ℤ and over ℝ |
| `exact` | `v` is exact |
| `balanced_identity` | `x(S)+x(13456)+x(457)+x(3467)+x(567)+x_1+2x_2 = 3x(N)` for every `x` (identity N7) |
| `v_Q` | `v(13456)=v(457)=v(3467)=v(567)=0` (by `decide`) |
| `gamma_zero` | `IsLeast (carrierDiffs vR 0 S) 1`, i.e. `γ_S(0)=1` (all six differences equal 1) |
| `eta_zero` | `IsGreatest (etaSet vR 0 S) 0`, i.e. `η_S(0)=0` |
| `counterexample_zero` | exactness, `0 ∈ Core`, `γ_S(0)=1`, `η_S(0)=0` together |
| `φ_mem_core` | `φ = a/4` is a core point |
| `gamma_phi`, `eta_phi`, `counterexample_phi` | `γ_S(φ)=3/4`, `η_S(φ)=0` |
| `m`, `m_vals` | singleton floors `m_i=v({i}) = (-3,-2,0,-1,-1,-1,-1)` |
| `stage1` | any common gain `t` (above `m`) of all seven players at a core point has `t ≤ 3/4`; `t=3/4` fixes players 3,4,6,7 at `φ` |
| `stage2` | on that face, player 5's gain is `≤ 3/2` and players 1,2 keep gains `≥ 9/4` |
| `stage3` | with player 5 also at `φ`, the common gain of players 1,2 is `≤ 9/4`, and equality forces `x = φ` |
| `φ_gains` | the gains of `φ` are `(9/4, 9/4, 3/4, 3/4, 3/2, 3/4, 3/4)` |

**Not formalized.** (i) The general definition of the Lmin selector and the standard step
"the three stage bounds, taken in increasing order of level, identify the leximin point";
`stage1`–`stage3` are exactly the three bounds used in that step. (ii) The null-player
extension to `n ≥ 7` (checked in Python to n = 12; one-paragraph hand proof in the note).
(iii) Theorem 1 (the through-six direction).
