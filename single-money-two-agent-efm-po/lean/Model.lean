import Mathlib.Tactic

open scoped BigOperators
namespace OneMoney
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]

structure Market (G : Type*) where
  v₁ : G → ℝ
  v₂ : G → ℝ
  h₁ : ∀ g, 0 ≤ v₁ g
  h₂ : ∀ g, 0 ≤ v₂ g

def worth (v : G → ℝ) (A : Finset G) : ℝ := ∑ g ∈ A, v g

def Market.swap (m : Market G) : Market G := ⟨m.v₂,m.v₁,m.h₂,m.h₁⟩

def own₁ (m : Market G) (A : Finset G) : ℝ := worth m.v₁ A
def own₂ (m : Market G) (A : Finset G) : ℝ := worth m.v₂ Aᶜ
def total₁ (m : Market G) : ℝ := worth m.v₁ Finset.univ
def total₂ (m : Market G) : ℝ := worth m.v₂ Finset.univ

def deficit₁ (m : Market G) (A : Finset G) : ℝ := total₁ m - 2*own₁ m A
def deficit₂ (m : Market G) (A : Finset G) : ℝ := total₂ m - 2*own₂ m A

def Surplus (m : Market G) (A : Finset G) : Prop := deficit₁ m A + deficit₂ m A ≤ 0

def stockNeeded (m : Market G) (A : Finset G) : ℝ := max 0 (max (deficit₁ m A) (deficit₂ m A))

/-- Goods go to A and its complement; the whole homogeneous stock M is
split between x and M−x. -/
def Feasible (M x : ℝ) : Prop := 0 ≤ x ∧ x ≤ M

def u₁ (m : Market G) (A : Finset G) (x : ℝ) : ℝ := own₁ m A+x
def u₂ (m : Market G) (A : Finset G) (M x : ℝ) : ℝ := own₂ m A+(M-x)

def EF (m : Market G) (A : Finset G) (M x : ℝ) : Prop :=
  worth m.v₁ Aᶜ+(M-x) ≤ u₁ m A x ∧ worth m.v₂ A+x ≤ u₂ m A M x

/-- Both EFM directions. Under feasibility and nonnegative values this is
equivalent to allowing the no-envy alternative for a cashless bundle. -/
def EFM (m : Market G) (A : Finset G) (M x : ℝ) : Prop :=
  (if 0 < M-x then worth m.v₁ Aᶜ+(M-x) ≤ u₁ m A x else
     Aᶜ = ∅ ∨ ∃ g ∈ Aᶜ, worth m.v₁ (Aᶜ.erase g) ≤ u₁ m A x) ∧
  (if 0 < x then worth m.v₂ A+x ≤ u₂ m A M x else
     A = ∅ ∨ ∃ g ∈ A, worth m.v₂ (A.erase g) ≤ u₂ m A M x)

def IntegralPO (m : Market G) (A : Finset G) (M x : ℝ) : Prop :=
  ∀ (B : Finset G) (y : ℝ), Feasible M y →
    u₁ m A x ≤ u₁ m B y → u₂ m A M x ≤ u₂ m B M y →
    u₁ m B y ≤ u₁ m A x ∧ u₂ m B M y ≤ u₂ m A M x

theorem worth_compl (v : G → ℝ) (A : Finset G) :
    worth v Aᶜ+worth v A = worth v Finset.univ :=
  Finset.sum_compl_add_sum _ _

omit [Fintype G] in
theorem worth_erase (v : G → ℝ) (A : Finset G) {g : G} (hg : g ∈ A) :
    worth v (A.erase g)+v g = worth v A :=
  Finset.sum_erase_add _ _ hg

omit [Fintype G] [DecidableEq G] in
theorem worth_nonneg (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) (A : Finset G) :
    0 ≤ worth v A := Finset.sum_nonneg fun g _ => hv g

theorem deficit₁_compl (m : Market G) (A : Finset G) :
    deficit₁ m Aᶜ = -deficit₁ m A := by
  have h := worth_compl m.v₁ A
  unfold deficit₁ own₁ total₁
  linarith

theorem deficit₂_compl (m : Market G) (A : Finset G) :
    deficit₂ m Aᶜ = -deficit₂ m A := by
  have h := worth_compl m.v₂ A
  unfold deficit₂ own₂ total₂
  rw [compl_compl]
  linarith

theorem surplus_either (m : Market G) (A : Finset G) : Surplus m A ∨ Surplus m Aᶜ := by
  unfold Surplus
  rw [deficit₁_compl,deficit₂_compl]
  by_cases h : deficit₁ m A+deficit₂ m A ≤ 0
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem stock_nonneg (m : Market G) (A : Finset G) : 0 ≤ stockNeeded m A := le_max_left _ _

theorem fixed_partition_ef (m : Market G) (A : Finset G) (M x : ℝ) :
    EF m A M x ↔ deficit₁ m A ≤ 2*x-M ∧ 2*x-M ≤ -deficit₂ m A := by
  have h1 := worth_compl m.v₁ A
  have h2 := worth_compl m.v₂ A
  unfold EF deficit₁ deficit₂ total₁ total₂ u₁ u₂ own₁ own₂
  constructor <;> rintro ⟨hA,hB⟩ <;> exact ⟨by linarith,by linarith⟩

theorem fixed_partition_ef_exists (m : Market G) (A : Finset G) (M : ℝ) :
    (∃ x, Feasible M x ∧ EF m A M x) ↔ Surplus m A ∧ stockNeeded m A ≤ M := by
  constructor
  · rintro ⟨x,⟨hx0,hxM⟩,he⟩
    obtain ⟨h₁,h₂⟩ := (fixed_partition_ef m A M x).mp he
    exact ⟨by unfold Surplus; linarith,
      max_le (hx0.trans hxM) (max_le (by linarith) (by linarith))⟩
  · rintro ⟨hs,hM⟩
    obtain ⟨hM0,hm⟩ := max_le_iff.mp hM
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
    let x := max 0 ((M+deficit₁ m A)/2)
    have hs' : deficit₁ m A+deficit₂ m A ≤ 0 := hs
    have hx : x ≤ M := max_le hM0 (by linarith)
    refine ⟨x,⟨le_max_left ..,hx⟩,(fixed_partition_ef m A M x).mpr ⟨?_,?_⟩⟩
    · have h := le_max_right (0:ℝ) ((M+deficit₁ m A)/2)
      change (M+deficit₁ m A)/2 ≤ x at h
      linarith
    · have h : x ≤ (M-deficit₂ m A)/2 := max_le (by linarith) (by linarith)
      linarith

theorem surplus_minimum (m : Market G) :
    ∃ A : Finset G, Surplus m A ∧ ∀ B, Surplus m B → stockNeeded m A ≤ stockNeeded m B := by
  classical
  let S : Finset (Finset G) := Finset.univ.filter (Surplus m)
  have hS : S.Nonempty := by
    rcases surplus_either m ∅ with h|h
    · exact ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    · exact ⟨(∅ : Finset G)ᶜ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image S (stockNeeded m) hS
  exact ⟨A,(Finset.mem_filter.mp hA).2,fun B hB => hmin B
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩)⟩

def thresholdGoods (m : Market G) : Finset G := (surplus_minimum m).choose

def efThreshold (m : Market G) : ℝ := stockNeeded m (thresholdGoods m)

theorem threshold_certificate (m : Market G) :
    Surplus m (thresholdGoods m) ∧ ∀ B, Surplus m B → efThreshold m ≤ stockNeeded m B :=
  (surplus_minimum m).choose_spec

theorem ef_exists_iff (m : Market G) (M : ℝ) :
    (∃ (A : Finset G) (x : ℝ), Feasible M x ∧ EF m A M x) ↔ efThreshold m ≤ M := by
  constructor
  · rintro ⟨A,x,hx,he⟩
    obtain ⟨hS,hM⟩ := (fixed_partition_ef_exists m A M).mp ⟨x,hx,he⟩
    exact ((threshold_certificate m).2 A hS).trans hM
  · intro h
    obtain ⟨x,hx,he⟩ := (fixed_partition_ef_exists m (thresholdGoods m) M).mpr
      ⟨(threshold_certificate m).1,h⟩
    exact ⟨_,x,hx,he⟩

end
end OneMoney

#print axioms OneMoney.fixed_partition_ef_exists
#print axioms OneMoney.surplus_minimum
#print axioms OneMoney.ef_exists_iff
