import Mathlib

/-!
# Definitions of Section 2 and the elementary tools of Section 3

Players are `Fin n`; allocations are `Fin n → ℝ`; a game is `Finset (Fin n) → ℝ`.
**Paper player `i` is `Fin` index `i - 1`.**
-/

namespace ExactGames

open Finset

variable {n : ℕ}

/-- `x(S)`. -/
abbrev xs (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, x i

/-- The core. -/
def Core (v : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | xs x univ = v univ ∧ ∀ S, v S ≤ xs x S}

/-- Slack `s_x(S) = x(S) - v(S)`. -/
def slack (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := xs x S - v S

/-- `S` is `x`-tight. -/
def Tight (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) (S : Finset (Fin n)) : Prop := xs x S = v S

/-- Exact: every coalition (nonempty set) attains its worth at some core allocation. -/
def IsExact (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ x ∈ Core v, xs x S = v S

def ZeroNormalized (v : Finset (Fin n) → ℝ) : Prop := ∀ i, v {i} = 0

/-- `v` is decomposable: `N` splits into two nonempty parts with `v` additive across them. -/
def Decomposable (v : Finset (Fin n) → ℝ) : Prop :=
  ∃ N1 : Finset (Fin n), N1.Nonempty ∧ N1ᶜ.Nonempty ∧ ∀ S, v S = v (S ∩ N1) + v (S ∩ N1ᶜ)

/-- A cut `(L, H)` of `x`: nonempty, `H = N \ L`, and `x_i < x_j` for `i ∈ L`, `j ∈ H`. -/
def IsCut (x : Fin n → ℝ) (L H : Finset (Fin n)) : Prop :=
  L.Nonempty ∧ H.Nonempty ∧ H = Lᶜ ∧ ∀ i ∈ L, ∀ j ∈ H, x i < x j

/-- Definition 2.1: the exact partition property. -/
def ExactPartition (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ L H, IsCut x L H → Tight v x H

lemma nonneg_of_core {v : Finset (Fin n) → ℝ} (hz : ZeroNormalized v) {x : Fin n → ℝ}
    (hx : x ∈ Core v) (i : Fin n) : 0 ≤ x i := by
  have := hx.2 {i}; simpa [hz i] using this

/-! ## Lemma 3.1 (lower envelope) -/

/-- The lower envelope `v(S) = min_j g^j(S)` of `k ≥ 1` vectors. -/
def envelope {k : ℕ} (hk : 0 < k) (G : Fin k → Fin n → ℝ) : Finset (Fin n) → ℝ :=
  fun S => (univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, mem_univ _⟩ (fun j => xs (G j) S)

section envelope
variable {k : ℕ} (hk : 0 < k) (G : Fin k → Fin n → ℝ)

lemma envelope_le (S : Finset (Fin n)) (j : Fin k) : envelope hk G S ≤ xs (G j) S :=
  inf'_le _ (mem_univ j)

lemma envelope_attained (S : Finset (Fin n)) : ∃ j, envelope hk G S = xs (G j) S := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin k)))
    ⟨⟨0, hk⟩, mem_univ _⟩ (fun j => xs (G j) S)
  exact ⟨j, hj⟩

variable {τ : ℝ} (hτ : ∀ j, xs (G j) univ = τ)
include hτ

lemma envelope_univ : envelope hk G univ = τ := by
  obtain ⟨j, hj⟩ := envelope_attained hk G univ
  rw [hj, hτ]

/-- **Lemma 3.1**: `G ⊆ Core(v)`. -/
theorem envelope_mem_core (j : Fin k) : G j ∈ Core (envelope hk G) :=
  ⟨by rw [envelope_univ hk G hτ, hτ], fun S => envelope_le hk G S j⟩

/-- **Lemma 3.1**: `v` is exact. -/
theorem envelope_exact : IsExact (envelope hk G) := by
  intro S _
  obtain ⟨j, hj⟩ := envelope_attained hk G S
  exact ⟨G j, envelope_mem_core hk G hτ j, hj.symm⟩

omit hτ in
/-- **Lemma 3.1**: zero-normalized if the vectors are nonnegative and every coordinate
vanishes in some member. -/
theorem envelope_zeroNormalized (hnn : ∀ j i, 0 ≤ G j i) (hz : ∀ i, ∃ j, G j i = 0) :
    ZeroNormalized (envelope hk G) := by
  intro i
  obtain ⟨j, hj⟩ := hz i
  apply le_antisymm
  · have := envelope_le hk G {i} j; simpa [hj] using this
  · apply le_inf'; intro j' _; simpa using hnn j' i

end envelope

/-! ## Lemma 3.2 (crossing budget) -/

/-- **Lemma 3.2.** In a zero-normalized exact game, for `x ∈ Core(v)` and `x`-tight
`S₁, S₂`: `s_x(S₁ ∩ S₂) ≤ x(N \ (S₁ ∪ S₂))`. -/
theorem crossing_budget {v : Finset (Fin n) → ℝ} (hv : IsExact v) (hz : ZeroNormalized v)
    (hv0 : v ∅ = 0) {x : Fin n → ℝ} (hx : x ∈ Core v) {S₁ S₂ : Finset (Fin n)}
    (h₁ : Tight v x S₁) (h₂ : Tight v x S₂) :
    slack v x (S₁ ∩ S₂) ≤ xs x (S₁ ∪ S₂)ᶜ := by
  have hsplit : ∀ y : Fin n → ℝ, xs y S₁ + xs y S₂ = xs y (S₁ ∪ S₂) + xs y (S₁ ∩ S₂) :=
    fun y => (sum_union_inter).symm
  have hcompl : ∀ y : Fin n → ℝ, xs y (S₁ ∪ S₂) + xs y (S₁ ∪ S₂)ᶜ = xs y univ :=
    fun y => sum_add_sum_compl _ _
  have hxR : 0 ≤ xs x (S₁ ∪ S₂)ᶜ :=
    sum_nonneg fun i _ => nonneg_of_core hz hx i
  rcases (S₁ ∩ S₂).eq_empty_or_nonempty with hC | hC
  · simp only [slack, hC, hv0, sum_empty, sub_zero]; exact hxR
  · obtain ⟨z, hz', hzC⟩ := hv _ hC
    have hzR : 0 ≤ xs z (S₁ ∪ S₂)ᶜ := sum_nonneg fun i _ => nonneg_of_core hz hz' i
    have e1 := hsplit x; have e2 := hsplit z
    have c1 := hcompl x; have c2 := hcompl z
    have z1 := hz'.2 S₁; have z2 := hz'.2 S₂
    unfold slack; unfold Tight at h₁ h₂
    have hxN := hx.1; have hzN := hz'.1
    linarith

/-! ## Section 7: rigidity and Proposition 7.1 -/

/-- **Lemma 7.2 (rigidity).** If `S₁, S₂` partition `N` and are `φ`-tight for some
`φ ∈ Core(v)`, every core allocation pays each exactly its worth, and
`v(S₁) + v(S₂) = v(N)`. -/
theorem rigidity {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hφ : φ ∈ Core v)
    {S₁ S₂ : Finset (Fin n)} (hS : S₂ = S₁ᶜ) (h₁ : Tight v φ S₁) (h₂ : Tight v φ S₂) :
    v S₁ + v S₂ = v univ ∧ ∀ x ∈ Core v, Tight v x S₁ ∧ Tight v x S₂ := by
  subst hS
  have hsum : ∀ y : Fin n → ℝ, xs y S₁ + xs y S₁ᶜ = xs y univ := fun y => sum_add_sum_compl _ _
  have hN : v S₁ + v S₁ᶜ = v univ := by
    unfold Tight at h₁ h₂; rw [← h₁, ← h₂, hsum, hφ.1]
  refine ⟨hN, fun x hx => ?_⟩
  have a := hx.2 S₁; have b := hx.2 S₁ᶜ; have c := hsum x; have d := hx.1
  unfold Tight; constructor <;> linarith

/-- **Proposition 7.1** (the case `q = 0`; `p = 0` is symmetric): at a cut `(L, {f, g})` of
`φ ∈ Core(v)` in a zero-normalized game, the singleton `{g}` is not `φ`-tight. -/
theorem prop_pq1 {v : Finset (Fin n) → ℝ} (hz : ZeroNormalized v) {φ : Fin n → ℝ}
    (hφ : φ ∈ Core v) {L H : Finset (Fin n)} (hcut : IsCut φ L H) {g : Fin n} (hg : g ∈ H) :
    ¬ Tight v φ {g} := by
  intro ht
  obtain ⟨i, hi⟩ := hcut.1
  have h1 := hcut.2.2.2 i hi g hg
  have h2 := nonneg_of_core hz hφ i
  unfold Tight at ht
  simp [hz g] at ht
  linarith

end ExactGames
