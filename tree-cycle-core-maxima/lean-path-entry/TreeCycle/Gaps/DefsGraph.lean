import TreeCycle.Gaps.DefsReal

/-!
# Gaps: markets on an arbitrary sector graph, and the cycle market `M_(G,q)` (no proofs)

`manuscript.tex` l. 249–323 (model), l. 357–378 (`thm:class`), l. 669–785 (subdivision,
zero sectors, proof of `thm:class`(a)), l. 974–981 (the one-team market of `thm:class`(c)).

**Model.** Sectors `V` (a finite type, `K = |V|`), labels `J`. A market is a family of real
matrices `A u v : J → J → ℝ`; the worth of a team `t : V → J` is
`w(t) = Σ_u Σ_v A u v (t u) (t v)`. An edge `uv` of the paper carries the matrix
`A_uv = A u v + (A v u)ᵀ`. `M.OnGraph G` says the matrices are nonnegative and vanish off the
edges of `G` (so `M` is a market with sector graph `G`; zero matrices allowed, as in the paper).
Players are pairs `(u, j)`, a team is identified with the players `{(u, t u)}`, a matching is a
set of teams that pairwise differ in every sector, and `v(S)` is the largest worth of a
matching inside `S` (the empty matching has worth `0`).

**The cycle market.** For a cycle `c 0, c 1, …, c (n+2)` of `G` (`ℓ = n+3 ≥ 3` sectors), the
market obtained from `M_q` by `n` subdivisions of the edge carrying `B` (each with the column
maxima `D`) and by zero sectors (proof of `thm:class`(a), l. 735–758): the cycle edges carry
`A` (`c0 → c1`), `C` (`c1 → c2`), the diagonal matrix `diag D` (`c k → c (k+1)`,
`2 ≤ k ≤ n+1`) and `B` (between `c0` and `c (n+2)`, stored as `Bᵀ` on `c (n+2) → c0`); every
other pair of sectors carries `0`. `D_j = 2` for `j ∈ {O_s, L_s : s ≥ 1}`, `D_j = 0` for
`j ∈ {L_0, R_s}`.

This file is FROZEN: the check script compares its hash.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- A market with sectors `V` and labels `J`: one real matrix per ordered pair of sectors. -/
structure GMarket (V J : Type*) where
  A : V → V → J → J → ℝ

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- Worth of a team `t : V → J`. -/
def GMarket.worth (M : GMarket V J) (t : V → J) : ℝ := ∑ u, ∑ v, M.A u v (t u) (t v)

/-- The players of a team. -/
def gmembers (t : V → J) : Finset (V × J) := univ.image fun u => (u, t u)

/-- Payoff of a team. -/
def gpay (p : V × J → ℝ) (t : V → J) : ℝ := ∑ u, p (u, t u)

/-- A matching: distinct teams use distinct labels in every sector. -/
def GIsMatching (P : Finset (V → J)) : Prop :=
  ∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → ∀ u, t u ≠ t' u

open Classical in
/-- Matchings all of whose teams lie in `S`. -/
noncomputable def gmatchingsIn (S : Finset (V × J)) : Finset (Finset (V → J)) :=
  (univ : Finset (V → J)).powerset.filter fun P => GIsMatching P ∧ ∀ t ∈ P, gmembers t ⊆ S

lemma gempty_mem (S : Finset (V × J)) : ∅ ∈ gmatchingsIn S := by
  classical
  simp [gmatchingsIn, GIsMatching]

/-- Coalition worth `v(S)`. -/
noncomputable def GMarket.v (M : GMarket V J) (S : Finset (V × J)) : ℝ :=
  (gmatchingsIn S).sup' ⟨∅, gempty_mem S⟩ fun P => ∑ t ∈ P, M.worth t

/-- The core. -/
def GMarket.core (M : GMarket V J) : Set (V × J → ℝ) := coreOf M.v

/-- `M` is a market with sector graph `G`: nonnegative matrices, zero off the edges of `G`. -/
def GMarket.OnGraph (M : GMarket V J) (G : SimpleGraph V) : Prop :=
  (∀ u v i j, M.A u v i j ≠ 0 → G.Adj u v) ∧ ∀ u v i j, 0 ≤ M.A u v i j

/-- Admissible: `T > 0` and nonempty core. -/
def GMarket.Admissible (M : GMarket V J) : Prop := 0 < M.v univ ∧ M.core.Nonempty

/-! ## The cycle market `M_(G,q)` -/

/-- The column maxima `D` of `B`: `2` on `O_s` and on `L_s`, `s ≥ 1`; `0` on `L_0` and `R_s`. -/
def Dcol {q : ℕ} : Lab q → ℝ
  | Lab.L s => if s.val = 0 then 0 else 2
  | Lab.O _ => 2
  | Lab.R _ => 0

/-- Matrix on the cycle edge `c k → c (k+1)` (indices mod `n+3`): `A`, `C`, then `diag D`,
and `Bᵀ` on the closing edge `c (n+2) → c 0`. -/
def cycE (q n : ℕ) (k : Fin (n + 3)) (i j : Lab q) : ℝ :=
  if k.val = 0 then (triA i j : ℝ)
  else if k.val = 1 then (triC i j : ℝ)
  else if k.val = n + 2 then (triB j i : ℝ)
  else if i = j then Dcol i else 0

/-- The market `M_(G,q)` on the cycle `c` (other sectors are zero sectors). -/
def Mcyc (q n : ℕ) (c : Fin (n + 3) → V) : GMarket V (Lab q) where
  A u v i j := ∑ k : Fin (n + 3), if u = c k ∧ v = c (finRotate (n + 3) k) then cycE q n k i j else 0

/-- The lift `(z, D, …, D, 0, …, 0)` of a triangle allocation `z` (`lem:transfer`(a)):
sectors `c 0, c 1, c 2` get `z`, the subdivision sectors `c 3, …, c (n+2)` get `D`, all other
sectors `0`. -/
def cycLift (q n : ℕ) (c : Fin (n + 3) → V) (z : Player (Lab q) → ℝ) : V × Lab q → ℝ :=
  fun i => ∑ k : Fin (n + 3),
    if i.1 = c k then (if h : k.val < 3 then z (⟨k.val, h⟩, i.2) else Dcol i.2) else 0

/-- The matching `P_q = {N_s, E_s}` of the paper, `N_s = (a_(O_s), b_(R_s), c_(L_s))`,
`E_s = (a_(L_(s-1)), b_(L_(s-1)), c_(O_s))`. -/
def Pq (q : ℕ) : Finset (Team (Lab q)) :=
  (univ.image fun k : Fin q => (Lab.O k, Lab.R k, Lab.L k.succ)) ∪
    univ.image fun k : Fin q => (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k)

/-- Extension of a triangle team to all sectors (`lem:transfer`(c)): sector `c 0` gets `t₁`,
`c 1` gets `t₂`, every other sector gets `t₃`. -/
def cycExt {q n : ℕ} (c : Fin (n + 3) → V) (t : Team (Lab q)) : V → Lab q := fun u =>
  if u = c 0 then t.1 else if u = c 1 then t.2.1 else t.2.2

/-- The extended matching `P'` of the proof of `thm:class`(a). -/
def cycP (q n : ℕ) (c : Fin (n + 3) → V) : Finset (V → Lab q) := (Pq q).image (cycExt c)

/-! ## The one-team market of `thm:class`(c) -/

/-- One player per sector, value one on the edge `u₀v₀` and zero elsewhere. -/
def oneTeam (u₀ v₀ : V) : GMarket V Unit where
  A u v _ _ := if u = u₀ ∧ v = v₀ then 1 else 0

end TriMarket.Gaps

