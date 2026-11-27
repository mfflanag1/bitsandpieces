import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L01_exists_shrink

/-!
# Lemma L13: `cert_step`

Group: cert. Difficulty guess: hard. Uses: `exists_shrink` (L01_exists_shrink).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Moving a certificate along such a direction until a coordinate vanishes gives a certificate with
strictly smaller support.

**Proof hint.** Work on `ι = Finset (Fin n) ⊕ Fin n` with `x = Sum.elim lam wt` and `v = σ • Sum.elim z y`,
where `σ = 1` if `z` or `y` has a negative entry and `σ = -1` otherwise (then `hne` gives a
negative entry of `v`). `exists_shrink x v` gives `t`. New certificate: `μ' = μ + t σ a`, `lam'
= lam + t σ z`, `wt' = wt + t σ y`, constant `β + t σ b`. Nonnegativity from `exists_shrink`;
`wt' i = 0` off `S` because `wt i = 0` there forces `y i = 0`; identity and cost by linearity
(cost: `∑ lam' s = ∑ lam s + t σ γ a < γ μ'`). Support: `(univ.filter fun k => Sum.elim f g k ≠
0).card = suppCard f g` (`Finset.card_filter`, `Fintype.sum_sum_type`, then `←
Finset.card_filter` twice). -/
theorem cert_step {n : ℕ} {S : Finset (Fin n)} {s : Finset (Fin n) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ} (hc : IsCert S s γ μ lam wt)
    (a : ℝ) (y : Fin n → ℝ) (z : Finset (Fin n) → ℝ)
    (hid : ∃ b : ℝ, ∀ j, a * ind S j + ∑ T, z T * ind T j + y j = b)
    (hcost : ∑ T, z T * s T - γ * a = 0) (hy : ∀ i, wt i = 0 → y i = 0)
    (hz : ∀ T, lam T = 0 → z T = 0) (hne : (∃ i, y i ≠ 0) ∨ ∃ T, z T ≠ 0) :
    ∃ μ' lam' wt', IsCert S s γ μ' lam' wt' ∧ suppCard lam' wt' < suppCard lam wt := by
  classical
  obtain ⟨hlam, hwt, hwtS, ⟨β, hβ⟩, hcost0⟩ := id hc
  obtain ⟨b, hb⟩ := hid
  have hcount : ∀ (f : Finset (Fin n) → ℝ) (g : Fin n → ℝ),
      (univ.filter fun k : Finset (Fin n) ⊕ Fin n => Sum.elim f g k ≠ 0).card = suppCard f g := by
    intro f g
    unfold suppCard
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> split_ifs <;> simp_all
  obtain ⟨σ, hneg'⟩ : ∃ σ : ℝ, ∃ k, σ * Sum.elim z y k < 0 := by
    obtain ⟨k0, hk0⟩ : ∃ k, Sum.elim z y k ≠ 0 := by
      rcases hne with ⟨i, hi⟩ | ⟨T, hT⟩
      · exact ⟨Sum.inr i, hi⟩
      · exact ⟨Sum.inl T, hT⟩
    by_cases hneg : ∃ k, Sum.elim z y k < 0
    · obtain ⟨k, hk⟩ := hneg
      exact ⟨1, k, by rw [one_mul]; exact hk⟩
    · push_neg at hneg
      have hpos : 0 < Sum.elim z y k0 := lt_of_le_of_ne (hneg k0) (Ne.symm hk0)
      exact ⟨-1, k0, by linarith⟩
  have hx : ∀ k, 0 ≤ Sum.elim lam wt k := fun k => by
    rcases k with T | i
    exacts [hlam T, hwt i]
  have hv : ∀ k, Sum.elim lam wt k = 0 → σ * Sum.elim z y k = 0 := by
    intro k hk
    rcases k with T | i
    · have h0 : lam T = 0 := hk
      show σ * z T = 0
      rw [hz T h0, mul_zero]
    · have h0 : wt i = 0 := hk
      show σ * y i = 0
      rw [hy i h0, mul_zero]
  obtain ⟨t, ht0, hnn, hcard⟩ :=
    exists_shrink (Sum.elim lam wt) (fun k => σ * Sum.elim z y k) hx hv hneg'
  refine ⟨μ + t * σ * a, fun T => lam T + t * σ * z T, fun i => wt i + t * σ * y i, ?_, ?_⟩
  · unfold IsCert
    refine ⟨fun T => ?_, fun i => ?_, fun i hi => ?_, ⟨β + t * σ * b, fun j => ?_⟩, ?_⟩
    · have h := hnn (Sum.inl T)
      simp only [Sum.elim_inl] at h
      linarith
    · have h := hnn (Sum.inr i)
      simp only [Sum.elim_inr] at h
      linarith
    · show wt i + t * σ * y i = 0
      rw [hwtS i hi, hy i (hwtS i hi)]
      ring
    · dsimp only
      have e : ∑ T, (lam T + t * σ * z T) * ind T j =
          ∑ T, lam T * ind T j + t * σ * ∑ T, z T * ind T j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun T _ => by ring
      rw [e]
      linear_combination hβ j + t * σ * hb j
    · dsimp only
      have e : ∑ T, (lam T + t * σ * z T) * s T =
          ∑ T, lam T * s T + t * σ * ∑ T, z T * s T := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun T _ => by ring
      rw [e]
      have hz0 : t * σ * (∑ T, z T * s T - γ * a) = 0 := by rw [hcost, mul_zero]
      nlinarith [hz0, hcost0]
  · rw [← hcount, ← hcount]
    have hfilt : (univ.filter fun k : Finset (Fin n) ⊕ Fin n =>
        Sum.elim (fun T => lam T + t * σ * z T) (fun i => wt i + t * σ * y i) k ≠ 0) =
        univ.filter fun k : Finset (Fin n) ⊕ Fin n =>
          Sum.elim lam wt k + t * (σ * Sum.elim z y k) ≠ 0 :=
      Finset.filter_congr fun k _ => by
        rcases k with T | i <;> simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc]
    rw [hfilt]
    exact hcard

end CarrierSkel
