import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L41_piW_sum

/-!
# Lemma L49: `prob_all_ge`

Group: hier. Difficulty guess: medium. Uses: `piW_sum` (L41_piW_sum).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Independence: `P(min_j h_j ≥ r) = (Σ_{h=r}^{d0} p_h)^k`.

**Proof hint.** Write the indicator as `Π_j [r ≤ |H j|]` (`Finset.prod_ite_eq`/`Finset.prod_boole`), so the left side is `Σ_H Π_j piW(H j)[r ≤ |H j|] = Π_j Σ_s piW(s)[r ≤ |s|]` (`Fintype.prod_sum`). Each factor: group by card as in `piW_sum`: `Σ_{h=r}^{d0} p_h` (for `r ≥ 1`; terms with `h > d0` vanish). `prod_const`, `card_fin`. -/
theorem prob_all_ge {k : ℕ} (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam) (r : ℕ) (hr : 1 ≤ r) :
    ∑ H : Cfg k m, mu d0 m lam H * (if ∀ j, r ≤ (H j).card then (1 : ℝ) else 0) =
      (∑ h ∈ Icc r d0, ph d0 lam h) ^ k := by
  have key : ∑ s : Finset (Fin m), piW d0 m lam s * (if r ≤ s.card then (1:ℝ) else 0) =
      ∑ h ∈ Icc r d0, ph d0 lam h := by
    set g : ℕ → ℝ := fun h => if r ≤ h ∧ h ≤ d0 then ph d0 lam h / ((m.choose h : ℕ) : ℝ) else 0
      with hg
    have h1 : ∑ s : Finset (Fin m), piW d0 m lam s * (if r ≤ s.card then (1:ℝ) else 0) =
        ∑ t ∈ (univ : Finset (Fin m)).powerset, g t.card := by
      rw [Finset.powerset_univ]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold piW
      by_cases h1 : t.card ≤ d0 <;> by_cases h2 : r ≤ t.card <;> simp [hg, h1, h2]
    have hsub : Icc r d0 ⊆ range (m + 1) :=
      fun x hx => Finset.mem_range.2 (by have := Finset.mem_Icc.1 hx; omega)
    have hzero : ∀ h ∈ range (m + 1), h ∉ Icc r d0 → m.choose h • g h = 0 := by
      intro h _ hh
      have : ¬ (r ≤ h ∧ h ≤ d0) := fun h' => hh (Finset.mem_Icc.2 h')
      simp [hg, this]
    have h2 : ∑ h ∈ range (m + 1), m.choose h • g h = ∑ h ∈ Icc r d0, ph d0 lam h := by
      rw [← Finset.sum_subset hsub hzero]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh' := Finset.mem_Icc.1 hh
      have hc : ((m.choose h : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      simp only [hg, if_pos hh', nsmul_eq_mul]
      field_simp
    rw [h1, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin, h2]
  have hind : ∀ H : Cfg k m, (if ∀ j, r ≤ (H j).card then (1:ℝ) else 0) =
      ∏ j, (if r ≤ (H j).card then (1:ℝ) else 0) := fun H => by
    rw [Finset.prod_boole]
    simp
  have hfac : ∀ H : Cfg k m, mu d0 m lam H * (if ∀ j, r ≤ (H j).card then (1:ℝ) else 0) =
      ∏ j, (piW d0 m lam (H j) * (if r ≤ (H j).card then (1:ℝ) else 0)) := fun H => by
    rw [hind H, Finset.prod_mul_distrib]
    rfl
  calc ∑ H : Cfg k m, mu d0 m lam H * (if ∀ j, r ≤ (H j).card then (1:ℝ) else 0)
      = ∑ H : Cfg k m, ∏ j, (piW d0 m lam (H j) * (if r ≤ (H j).card then (1:ℝ) else 0)) :=
        Finset.sum_congr rfl fun H _ => hfac H
    _ = ∏ _j : Fin k, ∑ s : Finset (Fin m), piW d0 m lam s * (if r ≤ s.card then (1:ℝ) else 0) :=
        (Fintype.prod_sum fun _ s => piW d0 m lam s * (if r ≤ s.card then (1:ℝ) else 0)).symm
    _ = ∏ _j : Fin k, ∑ h ∈ Icc r d0, ph d0 lam h := Finset.prod_congr rfl fun j _ => key
    _ = (∑ h ∈ Icc r d0, ph d0 lam h) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Withholding.Skel
