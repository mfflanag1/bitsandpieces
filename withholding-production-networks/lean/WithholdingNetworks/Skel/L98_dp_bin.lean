import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L95_binP_facts

/-!
# Lemma L98: `dp_bin`

Group: wp. Difficulty guess: medium. Uses: `binP_facts` (L95_binP_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Destruction-proofness for the owners of one resource: raising the count of resource `j` from `c_j` to `c'` does not lower their total payment (paper l. 1558–1563; eq. `dp` is implied by eq. `wp`).

**Proof hint.** Coalition `S = {(j, o) | o < c'}` at the high profile `binP (update c j c')`, withdrawals `δ = binP (update c j c') - binP c` (one unit for `c_j ≤ o < c'`, supported on `S`, `0 ≤ δ ≤ b`). `hy.wp` and `leoS δ S ≥ 0` give `y_S(low) ≤ y_S(high)`; `y_S(high) = tot` at the high profile, and `y_S(low) ≥ tot y c j` (drop the nonnegative payments of `c_j ≤ o < c'`). -/
theorem dp_bin {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (c : Fin (n + 2) → ℕ) (hc : ∀ j, c j ≤ n0) (j : Fin (n + 2)) (c' : ℕ) (hcc : c j ≤ c')
    (hc' : c' ≤ n0) : tot y c j ≤ tot y (Function.update c j c') j := by
  have hc2 : ∀ i, Function.update c j c' i ≤ n0 := by
    intro i
    by_cases hi : i = j
    · rw [hi, Function.update_self]
      exact hc'
    · rw [Function.update_of_ne hi]
      exact hc i
  have hH := (binP_facts (n0 := n0) _ hc2).1
  have hL := (binP_facts (n0 := n0) c hc).1
  have hmono : ∀ o : WOwner n n0,
      binP (n0 := n0) c o ≤ binP (n0 := n0) (Function.update c j c') o := by
    rintro ⟨i, b⟩
    simp only [binP]
    by_cases hi : i = j
    · rw [hi, Function.update_self]
      split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
    · simp [Function.update_of_ne hi]
  have hδnn : ∀ o : WOwner n n0, 0 ≤ binP (n0 := n0) (Function.update c j c') o - binP c o :=
    fun o => sub_nonneg.mpr (hmono o)
  have hsumS : ∀ f : WOwner n n0 → ℝ,
      ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c'), f o
        = ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < c'), f (j, b) := by
    intro f
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j, Finset.sum_filter]
    · apply Finset.sum_congr rfl
      intro b _
      simp
    · intro a' _ ha'
      simp [ha']
    · intro h
      exact absurd (mem_univ _) h
  have hδ : ∀ o : WOwner n n0,
      0 ≤ (fun o => binP (n0 := n0) (Function.update c j c') o - binP c o) o ∧
        (fun o => binP (n0 := n0) (Function.update c j c') o - binP c o) o
          ≤ binP (n0 := n0) (Function.update c j c') o := fun o =>
    ⟨hδnn o, by dsimp only; linarith [(hL o).1]⟩
  have hδS : ∀ o : WOwner n n0,
      o ∉ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c') →
      (fun o => binP (n0 := n0) (Function.update c j c') o - binP c o) o = 0 := by
    rintro ⟨i, b⟩ ho
    have ho' : ¬ (i = j ∧ b.val < c') := fun h =>
      ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [binP]
    by_cases hi : i = j
    · have hb : ¬ b.val < c' := fun h => ho' ⟨hi, h⟩
      have hb' : ¬ b.val < c j := fun h => hb (lt_of_lt_of_le h hcc)
      rw [hi, Function.update_self]
      simp [hb, hb']
    · simp [Function.update_of_ne hi]
  have hwp := hy.wp (binP (n0 := n0) (Function.update c j c')) hH
    (univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c'))
    (fun o => binP (n0 := n0) (Function.update c j c') o - binP c o) hδ hδS
  have hbd : binP (n0 := n0) (Function.update c j c')
      - (fun o => binP (n0 := n0) (Function.update c j c') o - binP c o) = binP (n0 := n0) c := by
    funext o
    simp
  rw [hbd] at hwp
  have hls : 0 ≤ leoS (fun o => binP (n0 := n0) (Function.update c j c') o - binP c o)
      (univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c')) := by
    unfold leoS
    apply Finset.le_inf'
    intro i _
    exact Finset.sum_nonneg (fun o _ => hδnn o)
  have hLS : ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < c j), y (binP (n0 := n0) c) (j, b)
      ≤ ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < c'), y (binP (n0 := n0) c) (j, b) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hb).2 hcc⟩)
      (fun b _ _ => hy.nonneg _ hL _)
  have hfin2 : ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c'), y (binP (n0 := n0) c) o
      ≤ ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c'),
          y (binP (n0 := n0) (Function.update c j c')) o := by
    linarith [hwp, hls]
  unfold tot
  rw [Function.update_self]
  calc ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < c j), y (binP (n0 := n0) c) (j, b)
      ≤ ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < c'), y (binP (n0 := n0) c) (j, b) := hLS
    _ = ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c'), y (binP (n0 := n0) c) o :=
        (hsumS (fun o => y (binP (n0 := n0) c) o)).symm
    _ ≤ ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c'),
          y (binP (n0 := n0) (Function.update c j c')) o := hfin2
    _ = ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < c'),
          y (binP (n0 := n0) (Function.update c j c')) (j, b) :=
        hsumS (fun o => y (binP (n0 := n0) (Function.update c j c')) o)

end Withholding.Skel
