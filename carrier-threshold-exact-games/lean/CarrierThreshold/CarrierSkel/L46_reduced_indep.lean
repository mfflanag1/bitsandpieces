import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.L41_kernel_transfer

/-!
# Lemma L46: `reduced_indep`

Group: quotient. Difficulty guess: medium. Uses: `kernel_transfer` (L41_kernel_transfer).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- The reduced support is linearly independent in `ℝ^3`.

**Proof hint.** Apply `kernel_transfer` to `yT T = if lam T ≠ 0 then y (idx T) else 0`. `∑ T, yT T * π(1_T)_r =
∑ T ∈ suppOf lam, y (idx T) * vec (idx T) r` (`Finset.sum_filter`, `hvec`) `= ∑ a ∈ selOf, y a *
vec a r` (`Finset.sum_image` with `hinj`) `= 0`. So `yT = 0`; for `a = idx T ∈ selOf`
(`Finset.mem_image`), `y a = yT T = 0`. -/
theorem reduced_indep {n L : ℕ} {S : Finset (Fin n)} {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ}
    (hind : IndepCols S lam wt) (coef : Fin 3 → Fin n → ℤ) (hker : KerProp S wt coef)
    (vec : Fin L → Fin 3 → ℤ) (idx : Finset (Fin n) → Fin L) (hvec : VecProp vec idx coef)
    (hinj : Set.InjOn idx (suppOf lam : Set (Finset (Fin n)))) :
    ∀ y : Fin L → ℝ, (∀ r, ∑ a ∈ selOf idx lam, y a * (vec a r : ℝ) = 0) →
      ∀ a ∈ selOf idx lam, y a = 0 := by
  intro y hy a ha
  have h0 : ∀ r, ∑ T, (if lam T ≠ 0 then y (idx T) else 0) * ∑ j ∈ T, (coef r j : ℝ) = 0 := by
    intro r
    have hr := hy r
    calc ∑ T, (if lam T ≠ 0 then y (idx T) else 0) * ∑ j ∈ T, (coef r j : ℝ)
        = ∑ T, (if lam T ≠ 0 then y (idx T) * (vec (idx T) r : ℝ) else 0) :=
          Finset.sum_congr rfl fun T _ => by
            rw [← hvec T r]
            split_ifs <;> simp
      _ = ∑ T ∈ suppOf lam, y (idx T) * (vec (idx T) r : ℝ) := by
          unfold suppOf
          rw [Finset.sum_filter]
      _ = ∑ a ∈ selOf idx lam, y a * (vec a r : ℝ) := by
          unfold selOf
          rw [Finset.sum_image hinj]
      _ = 0 := hr
  have key : ∀ T, (if lam T ≠ 0 then y (idx T) else 0) = 0 :=
    kernel_transfer hind coef hker (fun T => if lam T ≠ 0 then y (idx T) else 0)
      (fun T hT => by simp [hT]) h0
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha
  have hT0 : lam T ≠ 0 := by
    unfold suppOf at hT
    simpa using hT
  have := key T
  simpa [hT0] using this

end CarrierSkel
