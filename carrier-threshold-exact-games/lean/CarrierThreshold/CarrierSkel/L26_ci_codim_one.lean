import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L16_exists_min_diff
import CarrierThreshold.CarrierSkel.L17_ci_of_nonpos
import CarrierThreshold.CarrierSkel.L25_codim_one_mem_core

/-!
# Lemma L26: `ci_codim_one`

Group: game. Difficulty guess: medium. Uses: `exists_min_diff` (L16_exists_min_diff), `ci_of_nonpos` (L17_ci_of_nonpos), `codim_one_mem_core` (L25_codim_one_mem_core).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Theorem 1, second sentence, `|N \ S| = 1` (note.md l. 31, Lemma 4(b) l. 88).

**Proof hint.** `exists_min_diff` gives `C₀`; let `γ` be its difference (so `hγ` holds). If `γ ≤ 0` use
`ci_of_nonpos`. Otherwise `Finset.card_eq_one.mp hP` gives `p`; `codim_one_mem_core` gives the
point `x`; it weakly improves `S`, and its gain is `∑_S γ/|S| = γ` (`Finset.sum_ite_mem`/
`Finset.sum_congr`, `Finset.sum_const`, `nsmul_eq_mul`, `field_simp`). Take `g = γ`. -/
theorem ci_codim_one {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) {S : Finset (Fin n)} (hS2 : 2 ≤ S.card) (hP : Sᶜ.card = 1) :
    CI w ψ S := by
  obtain ⟨C₀, hC₀S, hne, hCS, hmin⟩ := exists_min_diff w ψ hS2
  by_cases hγ0 : slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ ≤ 0
  · exact ci_of_nonpos hψ hC₀S hne hCS hγ0
  push_neg at hγ0
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hP
  have hγall : ∀ C ⊆ S, C.Nonempty → C ≠ S →
      slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ ≤ slack w ψ (Sᶜ ∪ C) - slack w ψ C :=
    fun C hC hCne hCS' => hmin C hC hCne hCS'
  have hx := codim_one_mem_core hw hψ hp hS2 hγ0.le hγall
  generalize hγdef : slack w ψ (Sᶜ ∪ C₀) - slack w ψ C₀ = γ at hγ0 hx
  have hSg : (S.card : ℝ) * (γ / S.card) = γ := by
    have hcS : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine ⟨γ, ⟨_, hx, fun i hi => ?_, ?_⟩, γ, ⟨C₀, hC₀S, hne, hCS, hγdef.symm⟩, le_rfl⟩
  · rw [if_pos hi]
    exact le_add_of_nonneg_right (div_nonneg hγ0.le (Nat.cast_nonneg _))
  · rw [Finset.sum_congr rfl (fun i hi => if_pos hi), Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    linarith [hSg]

end CarrierSkel
