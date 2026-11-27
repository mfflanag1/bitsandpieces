import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L10_cert_pos

/-!
# Lemma L12: `cert_dir`

Group: cert. Difficulty guess: hard. Uses: `cert_pos` (L10_cert_pos).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- If the active columns of a certificate are dependent, there is a nonzero direction that
preserves the dual identity (homogeneously) and leaves the cost margin unchanged (vertex
argument behind note.md Lemma 5).

**Proof hint.** `unfold IndepCols at hdep; push_neg at hdep` gives `(a₀, y₀, z₀)` supported in the support, with
`a₀ ind S j + ∑ z₀ ind + y₀ j = 0` for all `j`, and not all zero. Let `β` be the certificate's
constant, `Φ = ∑ lam s - γ μ < 0`, `φ₀ = ∑ z₀ s - γ a₀`, `κ = φ₀ / Φ`, and take `a = a₀ - κ μ`,
`y = y₀ - κ wt`, `z = z₀ - κ lam`, `b = -κ β` (identity and cost by linearity,
`Finset.sum_sub_distrib`, `Finset.mul_sum`, `field_simp`). Supports: if `wt i = 0` then `y₀ i =
0`. Nonzero: if `y = 0` and `z = 0`, then `a ind S j = -κ β` for every `j`; at `j ∉ S` (exists,
`hSu`) this gives `κ β = 0`, and `β ≥ μ > 0` (`cert_pos`) gives `κ = 0`, so `y₀ = 0`, `z₀ = 0`,
and at `j ∈ S`, `a₀ = 0`: contradiction. -/
theorem cert_dir {n : ℕ} {S : Finset (Fin n)} {s : Finset (Fin n) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ} (hc : IsCert S s γ μ lam wt)
    (hs : ∀ T, 0 ≤ s T) (hγ : 0 < γ) (hSne : S.Nonempty) (hSu : S ≠ univ)
    (hdep : ¬ IndepCols S lam wt) :
    ∃ (a : ℝ) (y : Fin n → ℝ) (z : Finset (Fin n) → ℝ),
      (∃ b : ℝ, ∀ j, a * ind S j + ∑ T, z T * ind T j + y j = b) ∧
      ∑ T, z T * s T - γ * a = 0 ∧ (∀ i, wt i = 0 → y i = 0) ∧ (∀ T, lam T = 0 → z T = 0) ∧
      ((∃ i, y i ≠ 0) ∨ ∃ T, z T ≠ 0) := by
  classical
  obtain ⟨hlam, hwt, hwtS, ⟨β, hβ⟩, hcost⟩ := id hc
  obtain ⟨μpos, hμle⟩ := cert_pos hc hs hγ hSne
  have hβpos : 0 < β := lt_of_lt_of_le μpos (hμle β hβ)
  have hdep' := hdep
  unfold IndepCols at hdep'
  push_neg at hdep'
  obtain ⟨a₀, y₀, z₀, hy₀, hz₀, hid₀, hnz⟩ := hdep'
  have hΦ : ∑ T, lam T * s T - γ * μ < 0 := by linarith
  have hΦne : ∑ T, lam T * s T - γ * μ ≠ 0 := hΦ.ne
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (∑ T, z₀ T * s T - γ * a₀) / (∑ T, lam T * s T - γ * μ) :=
    ⟨_, rfl⟩
  have hκΦ : κ * (∑ T, lam T * s T - γ * μ) = ∑ T, z₀ T * s T - γ * a₀ := by
    rw [hκ]
    exact div_mul_cancel₀ _ hΦne
  refine ⟨a₀ - κ * μ, fun i => y₀ i - κ * wt i, fun T => z₀ T - κ * lam T,
    ⟨-κ * β, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    have e : ∑ T, (z₀ T - κ * lam T) * ind T j = ∑ T, z₀ T * ind T j - κ * ∑ T, lam T * ind T j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [e]
    linear_combination hid₀ j - κ * hβ j
  · dsimp only
    have e : ∑ T, (z₀ T - κ * lam T) * s T = ∑ T, z₀ T * s T - κ * ∑ T, lam T * s T := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [e]
    linear_combination (-1 : ℝ) * hκΦ
  · intro i hi
    simp [hi, hy₀ i hi]
  · intro T hT
    simp [hT, hz₀ T hT]
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hyz, hzz⟩ := hcon
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra h
      push_neg at h
      exact hSu (Finset.eq_univ_of_forall h)
    have hκβ : κ * β = 0 := by
      have h1 := hid₀ j
      have h2 := hβ j
      have hz' : ∑ T, z₀ T * ind T j = κ * ∑ T, lam T * ind T j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => by
          rw [show z₀ T = κ * lam T by linarith [hzz T]]
          ring
      have hy' : y₀ j = κ * wt j := by linarith [hyz j]
      have hind' : ind S j = 0 := by simp [ind, hj]
      rw [hind', hz', hy'] at h1
      rw [hind'] at h2
      linear_combination h1 - κ * h2
    have hκ0 : κ = 0 := (mul_eq_zero.mp hκβ).resolve_right hβpos.ne'
    have hy0 : ∀ i, y₀ i = 0 := fun i => by simpa [hκ0] using hyz i
    have hz0 : ∀ T, z₀ T = 0 := fun T => by simpa [hκ0] using hzz T
    obtain ⟨j', hj'⟩ := hSne
    have h1 := hid₀ j'
    have hz0' : ∑ T, z₀ T * ind T j' = 0 := by simp [hz0]
    rw [hz0', hy0 j'] at h1
    have ha0 : a₀ = 0 := by
      have : ind S j' = 1 := by simp [ind, hj']
      rw [this] at h1
      linarith
    obtain ⟨T, hT⟩ := hnz ha0 hy0
    exact hT (hz0 T)

end CarrierSkel
