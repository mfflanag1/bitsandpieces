import Closure

open scoped BigOperators
namespace OneMoney
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Original utilities with arbitrary positive constant rates on the
one homogeneous cash good. -/
structure RawMarket (G : Type*) where
  v₁ : G → ℝ
  v₂ : G → ℝ
  h₁ : ∀ g, 0 ≤ v₁ g
  h₂ : ∀ g, 0 ≤ v₂ g
  c₁ : ℝ
  c₂ : ℝ
  hc₁ : 0 < c₁
  hc₂ : 0 < c₂

def RawMarket.normalized (r : RawMarket G) : Market G :=
  ⟨fun g => r.v₁ g/r.c₁,fun g => r.v₂ g/r.c₂,
    fun g => div_nonneg (r.h₁ g) r.hc₁.le,fun g => div_nonneg (r.h₂ g) r.hc₂.le⟩

def rawU₁ (r : RawMarket G) (A : Finset G) (x : ℝ) : ℝ := worth r.v₁ A+r.c₁*x

def rawU₂ (r : RawMarket G) (A : Finset G) (M x : ℝ) : ℝ := worth r.v₂ Aᶜ+r.c₂*(M-x)

def RawEF (r : RawMarket G) (A : Finset G) (M x : ℝ) : Prop :=
  worth r.v₁ Aᶜ+r.c₁*(M-x) ≤ rawU₁ r A x ∧ worth r.v₂ A+r.c₂*x ≤ rawU₂ r A M x

def RawEFM (r : RawMarket G) (A : Finset G) (M x : ℝ) : Prop :=
  (if 0 < M-x then worth r.v₁ Aᶜ+r.c₁*(M-x) ≤ rawU₁ r A x else
     Aᶜ = ∅ ∨ ∃ g ∈ Aᶜ, worth r.v₁ (Aᶜ.erase g) ≤ rawU₁ r A x) ∧
  (if 0 < x then worth r.v₂ A+r.c₂*x ≤ rawU₂ r A M x else
     A = ∅ ∨ ∃ g ∈ A, worth r.v₂ (A.erase g) ≤ rawU₂ r A M x)

def RawIntegralPO (r : RawMarket G) (A : Finset G) (M x : ℝ) : Prop :=
  ∀ (B : Finset G) (y : ℝ), Feasible M y →
    rawU₁ r A x ≤ rawU₁ r B y → rawU₂ r A M x ≤ rawU₂ r B M y →
    rawU₁ r B y ≤ rawU₁ r A x ∧ rawU₂ r B M y ≤ rawU₂ r A M x

omit [Fintype G] [DecidableEq G] in
theorem scale_worth₁ (r : RawMarket G) (A : Finset G) :
    worth r.v₁ A = r.c₁ * worth r.normalized.v₁ A := by
  simp only [RawMarket.normalized,worth,Finset.mul_sum]
  simp [mul_comm r.c₁,div_mul_cancel₀ _ r.hc₁.ne']

omit [Fintype G] [DecidableEq G] in
theorem scale_worth₂ (r : RawMarket G) (A : Finset G) :
    worth r.v₂ A = r.c₂ * worth r.normalized.v₂ A := by
  simp only [RawMarket.normalized,worth,Finset.mul_sum]
  simp [mul_comm r.c₂,div_mul_cancel₀ _ r.hc₂.ne']

omit [Fintype G] [DecidableEq G] in
theorem scale_rawU₁ (r : RawMarket G) (A : Finset G) (x : ℝ) :
    rawU₁ r A x = r.c₁*u₁ r.normalized A x := by
  simp only [rawU₁,scale_worth₁,u₁,own₁,mul_add]

theorem scale_rawU₂ (r : RawMarket G) (A : Finset G) (M x : ℝ) :
    rawU₂ r A M x = r.c₂*u₂ r.normalized A M x := by
  simp only [rawU₂,scale_worth₂,u₂,own₂,mul_add]

theorem raw_ef_iff_normalized (r : RawMarket G) (A : Finset G) (M x : ℝ) :
    RawEF r A M x ↔ EF r.normalized A M x := by
  simp only [RawEF,EF,scale_rawU₁,scale_rawU₂,scale_worth₁,scale_worth₂,← mul_add,
    mul_le_mul_iff_right₀ r.hc₁,mul_le_mul_iff_right₀ r.hc₂]

theorem raw_efm_iff_normalized (r : RawMarket G) (A : Finset G) (M x : ℝ) :
    RawEFM r A M x ↔ EFM r.normalized A M x := by
  simp only [RawEFM,EFM,scale_rawU₁,scale_rawU₂,scale_worth₁,scale_worth₂,← mul_add,
    mul_le_mul_iff_right₀ r.hc₁,mul_le_mul_iff_right₀ r.hc₂]

theorem raw_po_iff_normalized (r : RawMarket G) (A : Finset G) (M x : ℝ) :
    RawIntegralPO r A M x ↔ IntegralPO r.normalized A M x := by
  simp only [RawIntegralPO,IntegralPO,scale_rawU₁,scale_rawU₂,
    mul_le_mul_iff_right₀ r.hc₁,mul_le_mul_iff_right₀ r.hc₂]

theorem raw_ef_exists_iff (r : RawMarket G) (M : ℝ) :
    (∃ (A : Finset G) (x : ℝ), Feasible M x ∧ RawEF r A M x) ↔
    efThreshold r.normalized ≤ M := by
  simp only [raw_ef_iff_normalized,ef_exists_iff]

theorem raw_above_threshold (r : RawMarket G) (M : ℝ) (h : efThreshold r.normalized ≤ M) :
    ∃ (A : Finset G) (x : ℝ), Feasible M x ∧ RawEF r A M x ∧ RawEFM r A M x ∧ RawIntegralPO r A M x := by
  simpa only [raw_ef_iff_normalized,raw_efm_iff_normalized,raw_po_iff_normalized] using
    above_threshold_ef_po r.normalized M h

theorem raw_below_threshold_fixed_endpoint (r : RawMarket G) (hD : 0 < efThreshold r.normalized) :
    ∃ (B : Finset G) (cashToFirst : Bool), ∀ M : ℝ, 0 ≤ M → M < efThreshold r.normalized →
      let x := if cashToFirst then M else 0
      Feasible M x ∧ RawEFM r B M x ∧ RawIntegralPO r B M x := by
  simpa only [raw_efm_iff_normalized,raw_po_iff_normalized] using
    below_threshold_fixed_endpoint r.normalized hD

theorem raw_exists_efm_integral_po (r : RawMarket G) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (A : Finset G) (x : ℝ), Feasible M x ∧ RawEFM r A M x ∧ RawIntegralPO r A M x := by
  simpa only [raw_efm_iff_normalized,raw_po_iff_normalized] using
    exists_efm_integral_po r.normalized M hM

end
end OneMoney

#print axioms OneMoney.raw_ef_iff_normalized
#print axioms OneMoney.raw_efm_iff_normalized
#print axioms OneMoney.raw_po_iff_normalized
#print axioms OneMoney.raw_ef_exists_iff
#print axioms OneMoney.raw_above_threshold
#print axioms OneMoney.raw_below_threshold_fixed_endpoint
#print axioms OneMoney.raw_exists_efm_integral_po
