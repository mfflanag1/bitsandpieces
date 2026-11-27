import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.Data33
import CarrierThreshold.CarrierSkel.Data42

/-!
# Sanity checks (fully proved; independent of the skeleton lemmas)

* `CI` is not vacuous: it fails for the seven-player game at `ψ = 0`
  (`sanity_not_ci_seven`, from `Carrier.counterexample_zero`), and holds in a trivial game
  (`sanity_ci_trivial`).
* The certificate hypotheses are satisfiable: the paper's identity (N7) gives an `IsCert`
  of value `0 < γ μ = 1` whose floors `(1, 2, 0)` have three levels (`sanity_cert_seven`), as
  the n = 7 failure requires; `EtaFeasible` and `IndepCols` are satisfiable.
* The exceptional six-player collection (TL) of note.md Lemma 6: its balanced identity, its
  three floor levels, and its image under `idx42` (zero floors `3, 4`, outside `5, 6`, paper
  numbering) is the support `(3, 9, 10)`, whose table entry is the solution
  `(2/3, 1/3, 1/3)`; `vec42 3 = (-1, 1, 1)` is the column `1_456`.
* Table sizes.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- (CI) fails for the seven-player game at `ψ = 0`. -/
theorem sanity_not_ci_seven : ¬ CI Carrier.vR 0 Carrier.S := by
  rintro ⟨t, ht, g, hg, hgt⟩
  have h1 := Carrier.gamma_zero.2 hg
  have h2 := Carrier.eta_zero.2 ht
  linarith

/-- (CI) holds for the zero game on three players with `S = {0, 1}`. -/
theorem sanity_ci_trivial : CI (fun _ : Finset (Fin 3) => (0 : ℝ)) 0 {0, 1} := by
  refine ⟨0, ⟨0, ⟨by simp, fun T => by simp⟩, fun i _ => le_rfl, by simp⟩, 0,
    ⟨{0}, by decide, by decide, by decide, by simp [slack]⟩, le_rfl⟩

/-- Integer coefficients of the (N7) certificate: `1_13456 + 1_457 + 1_3467 + 1_567`. -/
def lam7Z (T : Finset (Fin 7)) : ℤ :=
  if T = {0, 2, 3, 4, 5} ∨ T = {3, 4, 6} ∨ T = {2, 3, 5, 6} ∨ T = {4, 5, 6} then 1 else 0

/-- Floors of the (N7) certificate: `e_1 + 2 e_2`. -/
def wt7Z (j : Fin 7) : ℤ := if j = 0 then 1 else if j = 1 then 2 else 0

lemma ind_cast {n : ℕ} (T : Finset (Fin n)) (j : Fin n) :
    ind T j = ((if j ∈ T then 1 else 0 : ℤ) : ℝ) := by
  unfold ind; split_ifs <;> simp

set_option maxRecDepth 20000 in
lemma n7_identity_int : ∀ j : Fin 7,
    (if j ∈ Carrier.S then 1 else 0) + ∑ T, lam7Z T * (if j ∈ T then 1 else 0) + wt7Z j = 3 := by
  decide

set_option maxRecDepth 20000 in
lemma n7_cost_int : ∑ T, lam7Z T * (-Carrier.v T) = 0 := by decide

/-- The identity (N7) is an `IsCert` with `γ = μ = 1` and three floor levels. -/
theorem sanity_cert_seven :
    IsCert Carrier.S (slack Carrier.vR 0) 1 1 (fun T => (lam7Z T : ℝ)) (fun j => (wt7Z j : ℝ)) ∧
      ThreeLevels Carrier.S (fun j => (wt7Z j : ℝ)) := by
  refine ⟨⟨fun T => ?_, fun i => ?_, fun i hi => ?_, ⟨3, fun j => ?_⟩, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ (lam7Z T : ℝ); unfold lam7Z; split_ifs <;> norm_num
  · show (0 : ℝ) ≤ (wt7Z i : ℝ); unfold wt7Z; split_ifs <;> norm_num
  · have : i ≠ 0 ∧ i ≠ 1 := by
      constructor <;> rintro rfl <;> exact hi (by decide)
    simp [wt7Z, this.1, this.2]
  · have h := n7_identity_int j
    have h' : (((if j ∈ Carrier.S then 1 else 0) + ∑ T, lam7Z T * (if j ∈ T then 1 else 0)
        + wt7Z j : ℤ) : ℝ) = 3 := by exact_mod_cast h
    push_cast at h'
    simp only [ind_cast]
    push_cast
    linarith
  · have h : ((∑ T, lam7Z T * (-Carrier.v T) : ℤ) : ℝ) = 0 := by exact_mod_cast n7_cost_int
    push_cast at h
    have : ∑ T, (lam7Z T : ℝ) * slack Carrier.vR 0 T = ∑ T, (lam7Z T : ℝ) * (-(Carrier.v T : ℝ)) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      simp [slack, Carrier.vR]
    rw [this, h]; norm_num
  · refine ⟨0, by decide, 1, by decide, 2, by decide, ?_⟩
    simp [wt7Z]

/-- `EtaFeasible` is satisfiable (`d = 0`, `γ = 0`, nonnegative slacks). -/
theorem sanity_etaFeasible : EtaFeasible (slack Carrier.vR 0) Carrier.S 0 0 := by
  refine ⟨by simp, fun T => ?_, fun i _ => le_rfl, by simp⟩
  have : Carrier.vR T ≤ 0 := by
    simp only [Carrier.vR]; exact_mod_cast min_le_left _ _
  simp [slack]; linarith

/-- `IndepCols` is satisfiable (empty support). -/
theorem sanity_indepCols : IndepCols Carrier.S (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
  intro a y z hy hz h
  have hy' : ∀ i, y i = 0 := fun i => hy i rfl
  have hz' : ∀ T, z T = 0 := fun T => hz T rfl
  refine ⟨?_, hy', hz'⟩
  have h0 := h 0
  have hmem : (0 : Fin 7) ∈ Carrier.S := by decide
  simpa [hy', hz', ind, hmem] using h0

/-- The exceptional collection (TL), paper numbering `1..6` ↦ `0..5`:
`1_1234 + e_1 + 2 e_2 + 1_35 + 1_136 + 2·1_456 = 3·1_N`. -/
def lamExZ (T : Finset (Fin 6)) : ℤ :=
  if T = {2, 4} then 1 else if T = {0, 2, 5} then 1 else if T = {3, 4, 5} then 2 else 0

def wtExZ (j : Fin 6) : ℤ := if j = 0 then 1 else if j = 1 then 2 else 0

set_option maxRecDepth 20000 in
theorem sanity_exceptional_identity : ∀ j : Fin 6,
    (if j ∈ ({0, 1, 2, 3} : Finset (Fin 6)) then 1 else 0) +
      ∑ T, lamExZ T * (if j ∈ T then 1 else 0) + wtExZ j = 3 := by
  decide

theorem sanity_exceptional_levels :
    ThreeLevels ({0, 1, 2, 3} : Finset (Fin 6)) (fun j => (wtExZ j : ℝ)) := by
  refine ⟨0, by decide, 1, by decide, 2, by decide, ?_⟩
  simp [wtExZ]

/-- The residual columns `35, 136, 456` map to the reduced support `(3, 9, 10)` (zero floors
`z₁ = 2`, `z₂ = 3`, outside `p₁ = 4`, `p₂ = 5` in Lean numbering), whose certificate is the
solution with weights `2/3` (column `1_456`, `vec42 3 = (-1,1,1)`) and `1/3, 1/3`. -/
theorem sanity_exceptional_reduced :
    idx42 2 3 4 5 {2, 4} = 9 ∧ idx42 2 3 4 5 {0, 2, 5} = 10 ∧ idx42 2 3 4 5 {3, 4, 5} = 3 ∧
      ((3, 9, 10, .sol [0, 0, 0, (2/3), 0, 0, 0, 0, 0, (1/3), (1/3), 0]) : Entry 12) ∈ table42 ∧
      vec42 3 0 = -1 ∧ vec42 3 1 = 1 ∧ vec42 3 2 = 1 := by
  decide +kernel

theorem sanity_table_sizes : table33.length = 120 ∧ table42.length = 364 := by decide +kernel

end CarrierSkel
