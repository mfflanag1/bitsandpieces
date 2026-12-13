import TreeCycle.Leximin

/-!
# Three-sector (triangle) pair-additive assignment markets

The model of Section 2 of the tree–cycle paper, specialised to `K = 3` sectors
(sectors `0, 1, 2` here, `1, 2, 3` in the paper) and a finite label set `J`.

* A player is a pair `(sector, label) : Fin 3 × J`.
* A team is a triple of labels `(t₁, t₂, t₃) : J × J × J`; its worth is
  `A(t₁,t₂) + B(t₁,t₃) + C(t₂,t₃)`.
* A matching is a set of teams that pairwise differ in every coordinate.
* `v(S)` is the largest worth of a matching all of whose teams lie inside `S`.
* The core is `{p : p(N) = v(N), p(S) ≥ v(S) for all S}`.

Main general facts:
* `mem_core_iff` (Lemma `lem:core`): `p ∈ core ↔ p ≥ 0, p(N) = T, p(t) ≥ w(t)` for
  every team.
* `v_univ_eq_of_cover` : a nonnegative cover of total `W` and a matching of worth `W`
  pin `T = W` and put the cover in the core.
* `unmatched_le` (Lemma `lem:partial`(i)): `p(U) ≤ T - w(P)` for unmatched players `U`.
-/

namespace TriMarket

set_option linter.unusedSectionVars false

open Finset

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Players: `(sector, label)`. -/
abbrev Player (J : Type*) := Fin 3 × J
/-- Teams: one label per sector. -/
abbrev Team (J : Type*) := J × J × J

/-- A triangle market: pair-value matrices `A = A₁₂`, `B = A₁₃`, `C = A₂₃`. -/
structure Market (J : Type*) where
  A : J → J → ℚ
  B : J → J → ℚ
  C : J → J → ℚ

/-- Worth of a team. -/
def Market.worth (M : Market J) (t : Team J) : ℚ :=
  M.A t.1 t.2.1 + M.B t.1 t.2.2 + M.C t.2.1 t.2.2

/-- The three players of a team. -/
def members (t : Team J) : Finset (Player J) := {(0, t.1), (1, t.2.1), (2, t.2.2)}

/-- Payoff of a team under `p`. -/
def pay (p : Player J → ℚ) (t : Team J) : ℚ := p (0, t.1) + p (1, t.2.1) + p (2, t.2.2)

/-- A matching: distinct teams use distinct labels in every sector. -/
def IsMatching (P : Finset (Team J)) : Prop :=
  ∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → t.1 ≠ t'.1 ∧ t.2.1 ≠ t'.2.1 ∧ t.2.2 ≠ t'.2.2

open Classical in
/-- Matchings all of whose teams lie in the coalition `S`. -/
noncomputable def matchingsIn (S : Finset (Player J)) : Finset (Finset (Team J)) :=
  (univ : Finset (Team J)).powerset.filter fun P => IsMatching P ∧ ∀ t ∈ P, members t ⊆ S

lemma empty_mem_matchingsIn (S : Finset (Player J)) : ∅ ∈ matchingsIn S := by
  classical
  simp [matchingsIn, IsMatching]

/-- Coalition worth: the largest worth of a matching inside `S`. -/
noncomputable def Market.v (M : Market J) (S : Finset (Player J)) : ℚ :=
  (matchingsIn S).sup' ⟨∅, empty_mem_matchingsIn S⟩ fun P => ∑ t ∈ P, M.worth t

/-- The core of the market game. -/
def Market.core (M : Market J) : Set (Player J → ℚ) :=
  {p | ∑ i, p i = M.v univ ∧ ∀ S, M.v S ≤ ∑ i ∈ S, p i}

/-- `p` is nonnegative and covers every team. -/
def Market.Covers (M : Market J) (p : Player J → ℚ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ t, M.worth t ≤ pay p t

lemma sum_members (p : Player J → ℚ) (t : Team J) : ∑ i ∈ members t, p i = pay p t := by
  unfold members pay
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

lemma disjoint_members {t t' : Team J}
    (h : t.1 ≠ t'.1 ∧ t.2.1 ≠ t'.2.1 ∧ t.2.2 ≠ t'.2.2) : Disjoint (members t) (members t') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [members, mem_insert, mem_singleton] at hi hi'
  rcases hi with rfl | rfl | rfl <;> rcases hi' with h' | h' | h' <;>
    simp_all [Prod.ext_iff]

/-- The sum of `p` over the players of a matching. -/
lemma sum_biUnion_members {P : Finset (Team J)} (hP : IsMatching P) (p : Player J → ℚ) :
    ∑ i ∈ P.biUnion members, p i = ∑ t ∈ P, pay p t := by
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun t _ => sum_members p t
  · intro t ht t' ht' hne
    exact disjoint_members (hP t ht t' ht' hne)

lemma matching_worth_le_v (M : Market J) {P : Finset (Team J)} (hP : IsMatching P)
    {S : Finset (Player J)} (hS : ∀ t ∈ P, members t ⊆ S) :
    ∑ t ∈ P, M.worth t ≤ M.v S := by
  classical
  apply Finset.le_sup' (fun P => ∑ t ∈ P, M.worth t)
  simp only [matchingsIn, mem_filter, mem_powerset]
  exact ⟨subset_univ _, hP, hS⟩

lemma v_nonneg (M : Market J) (S : Finset (Player J)) : 0 ≤ M.v S := by
  have := matching_worth_le_v M (P := ∅) (by simp [IsMatching]) (S := S) (by simp)
  simpa using this

/-- A nonnegative cover dominates every coalition worth. -/
lemma v_le_of_covers (M : Market J) {p : Player J → ℚ} (hp : M.Covers p)
    (S : Finset (Player J)) : M.v S ≤ ∑ i ∈ S, p i := by
  classical
  apply Finset.sup'_le
  intro P hPm
  simp only [matchingsIn, mem_filter, mem_powerset] at hPm
  obtain ⟨-, hP, hS⟩ := hPm
  calc ∑ t ∈ P, M.worth t ≤ ∑ t ∈ P, pay p t := Finset.sum_le_sum fun t _ => hp.2 t
    _ = ∑ i ∈ P.biUnion members, p i := (sum_biUnion_members hP p).symm
    _ ≤ ∑ i ∈ S, p i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hS)
          fun i _ _ => hp.1 i

/-- **Lemma `lem:core`.** Core allocations are exactly the nonnegative vectors with
total `T` that cover every team. -/
theorem mem_core_iff (M : Market J) (p : Player J → ℚ) :
    p ∈ M.core ↔ M.Covers p ∧ ∑ i, p i = M.v univ := by
  constructor
  · rintro ⟨htot, hS⟩
    refine ⟨⟨fun i => ?_, fun t => ?_⟩, htot⟩
    · have := hS {i}
      simp only [sum_singleton] at this
      exact le_trans (v_nonneg M _) this
    · have h1 := matching_worth_le_v M (P := {t}) (by simp [IsMatching]) (S := members t)
        (by simp)
      have h2 := hS (members t)
      rw [sum_members] at h2
      simp only [sum_singleton] at h1
      exact le_trans h1 h2
  · rintro ⟨hc, htot⟩
    exact ⟨htot, v_le_of_covers M hc⟩

/-- A nonnegative cover of total `W` together with a matching of worth `W` pins the
grand worth `T = W`, and the cover is then a core allocation. -/
theorem v_univ_eq_of_cover (M : Market J) {p : Player J → ℚ} (hp : M.Covers p)
    {P : Finset (Team J)} (hP : IsMatching P) {W : ℚ} (hpW : ∑ i, p i = W)
    (hPW : ∑ t ∈ P, M.worth t = W) : M.v univ = W ∧ p ∈ M.core := by
  have h1 := v_le_of_covers M hp univ
  have h2 := matching_worth_le_v M hP (S := univ) (fun _ _ => subset_univ _)
  have hv : M.v univ = W := le_antisymm (hpW ▸ h1) (hPW ▸ h2)
  exact ⟨hv, (mem_core_iff M p).mpr ⟨hp, hpW.trans hv.symm⟩⟩

/-- Membership in the core once `T` is known. -/
theorem mem_core_of_cover (M : Market J) {T : ℚ} (hT : M.v univ = T) {p : Player J → ℚ}
    (hp : M.Covers p) (hpT : ∑ i, p i = T) : p ∈ M.core :=
  (mem_core_iff M p).mpr ⟨hp, hpT.trans hT.symm⟩

/-- **Lemma `lem:partial`(i).** The players `U` left unmatched by a matching `P` receive
at most the shortfall `T - w(P)` at every core allocation. -/
theorem unmatched_le (M : Market J) {P : Finset (Team J)} (hP : IsMatching P)
    {p : Player J → ℚ} (hp : p ∈ M.core) :
    ∑ i ∈ univ \ P.biUnion members, p i ≤ M.v univ - ∑ t ∈ P, M.worth t := by
  obtain ⟨hc, htot⟩ := (mem_core_iff M p).mp hp
  have hsplit := Finset.sum_sdiff (f := p) (subset_univ (P.biUnion members))
  rw [sum_biUnion_members hP] at hsplit
  have : ∑ t ∈ P, M.worth t ≤ ∑ t ∈ P, pay p t := Finset.sum_le_sum fun t _ => hc.2 t
  linarith

/-- The protection condition: `p i ≥ θ H i` for every player. -/
def Protected (H : Player J → ℚ) (θ : ℚ) (p : Player J → ℚ) : Prop := ∀ i, θ * H i ≤ p i

/-- `h` is the core maximum of player `i`. -/
def IsCoreMax (M : Market J) (i : Player J) (h : ℚ) : Prop :=
  (∃ p ∈ M.core, p i = h) ∧ ∀ p ∈ M.core, p i ≤ h

end TriMarket

