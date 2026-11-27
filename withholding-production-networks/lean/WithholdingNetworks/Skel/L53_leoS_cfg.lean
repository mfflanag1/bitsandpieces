import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L53: `leoS_cfg`

Group: leo. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `T(H) = m + (m-1) min_j h_j` for the Leontief institution (paper l. 1960).

**Proof hint.** Resource `j`'s total is `(m - |H j|)·1 + |H j|·m = m + (m-1)|H j|` (`Finset.sum_filter`, split `univ` into `H j` and its complement: `sum_ite_mem`, `card_compl`/`card_sdiff`). The map `t ↦ m + (m-1)t` is monotone (`m ≥ 1`), so it commutes with the minimum (`Finset.comp_inf'_eq_inf'_comp` or `le_antisymm` with `le_inf'` and `inf'_le` at a minimising `j`, `Finset.exists_mem_eq_inf'`). -/
theorem leoS_cfg {k m : ℕ} [NeZero k] (hm : 1 ≤ m) (H : Cfg k m) : leoS (cfgProf H) univ = Tv H := by
  have hsum : ∀ j : Fin k,
      ∑ o ∈ (univ : Finset (Fin k × Fin m)).filter (fun o => o.1 = j), cfgProf H o
        = (m : ℝ) + ((m : ℝ) - 1) * ((H j).card : ℝ) := by
    intro j
    rw [Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (fun h => absurd (mem_univ j) h)]
    simp only [if_true, cfgProf]
    have hb : ∀ b : Fin m, (if b ∈ H j then (m:ℝ) else 1)
          = 1 + ((m:ℝ)-1) * (if b ∈ H j then 1 else 0) := by
      intro b; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun b _ => hb b), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole]
    simp
  have hm' : (0:ℝ) ≤ (m:ℝ) - 1 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold leoS Tv minType
  simp only [hsum]
  apply le_antisymm
  · obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun j : Fin k => (H j).card)
    rw [hj0]
    exact Finset.inf'_le _ (mem_univ j0)
  · apply Finset.le_inf'
    intro j _
    have h1 : ((univ.inf' univ_nonempty fun j : Fin k => (H j).card : ℕ) : ℝ) ≤ ((H j).card : ℝ) := by
      exact_mod_cast Finset.inf'_le _ (mem_univ j)
    linarith [mul_le_mul_of_nonneg_left h1 hm']

end Withholding.Skel
