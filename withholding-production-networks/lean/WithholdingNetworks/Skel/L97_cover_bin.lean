import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L95_binP_facts
import WithholdingNetworks.Skel.L94_tot_sym

/-!
# Lemma L97: `cover_bin`

Group: wp. Difficulty guess: medium. Uses: `binP_facts` (L95_binP_facts), `tot_sym` (L94_tot_sym).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Coverage of `a` reporting owners of every resource at a binary profile: `a ≤ Σ_j a π_j`.

**Proof hint.** Coalition `S = {(j, o) | o < a}`; its resource sums are `a` (reports `1`), so its worth is `a` (`le_inf'`). Coverage (`hy.cover`). Its payment is `Σ_j a π_j = Σ_j (a/c_j) tot_j` (`tot_sym`, `sym_within`; if `a = 0` the claim is trivial). -/
theorem cover_bin {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (hs : IsSym y) (c : Fin (n + 2) → ℕ) (hc : ∀ j, c j ≤ n0) (a : ℕ) (ha : ∀ j, a ≤ c j) :
    (a : ℝ) ≤ ∑ j, (a : ℝ) / c j * tot y c j := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    simp
  · have hU : InUnit (binP (n0 := n0) c) := (binP_facts c hc).1
    have ha0 : a ≤ n0 := le_trans (ha 0) (hc 0)
    have hcj0 : ∀ j, (c j : ℝ) ≠ 0 := fun j => by
      have h1 := ha j
      exact_mod_cast (show c j ≠ 0 by omega)
    have hper : ∀ j : Fin (n + 2),
        ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.2.val < a ∧ o.1 = j), y (binP (n0 := n0) c) o
          = (a : ℝ) * (tot y c j / c j) := by
      intro j
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · have h2 : ∀ b : Fin n0,
            (if (j, b).2.val < a ∧ (j, b).1 = j then y (binP (n0 := n0) c) (j, b) else 0)
              = if b.val < a then tot y c j / c j else 0 := by
          intro b
          by_cases hb : b.val < a
          · have hbc : b.val < c j := lt_of_lt_of_le hb (ha j)
            have ht := tot_sym y hs c j (hc j) b hbc
            have hy' : y (binP (n0 := n0) c) (j, b) = tot y c j / c j := by
              rw [ht, mul_div_cancel_left₀ _ (hcj0 j)]
            simp [hb, hy']
          · simp [hb]
        have h3 : ∀ b : Fin n0, (if b.val < a then tot y c j / c j else (0 : ℝ))
            = (if b.val < a then (1 : ℝ) else 0) * (tot y c j / c j) := by
          intro b
          split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun b _ => (h2 b).trans (h3 b)), ← Finset.sum_mul,
          Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right ha0]
      · intro j' _ hj'
        simp [hj']
      · intro h
        exact absurd (mem_univ _) h
    have hfib := Finset.sum_fiberwise (univ.filter (fun o : WOwner n n0 => o.2.val < a))
      (fun o => o.1) (fun o => y (binP (n0 := n0) c) o)
    simp only [Finset.filter_filter] at hfib
    have hS : ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.2.val < a), y (binP (n0 := n0) c) o
        = ∑ j, (a : ℝ) * (tot y c j / c j) :=
      hfib.symm.trans (Finset.sum_congr rfl (fun j _ => hper j))
    have hres : ∀ j : Fin (n + 2),
        ∑ o ∈ (univ.filter (fun o : WOwner n n0 => o.2.val < a)).filter (fun o => o.1 = j),
          binP (n0 := n0) c o = (a : ℝ) := by
      intro j
      rw [Finset.filter_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · have h2 : ∀ b : Fin n0,
            (if (j, b).2.val < a ∧ (j, b).1 = j then binP (n0 := n0) c (j, b) else 0)
              = if b.val < a then (1 : ℝ) else 0 := by
          intro b
          by_cases hb : b.val < a
          · have hbc : b.val < c j := lt_of_lt_of_le hb (ha j)
            have hb1 : binP (n0 := n0) c (j, b) = 1 := by
              unfold binP
              simp only
              rw [if_pos hbc]
            simp [hb, hb1]
          · simp [hb]
        rw [Finset.sum_congr rfl (fun b _ => h2 b), Finset.sum_boole, Fin.card_filter_val_lt,
          min_eq_right ha0]
      · intro j' _ hj'
        simp [hj']
      · intro h
        exact absurd (mem_univ _) h
    have hleo : leoS (binP (n0 := n0) c) (univ.filter (fun o : WOwner n n0 => o.2.val < a))
        = (a : ℝ) := by
      unfold leoS
      simp only [hres]
      rw [Finset.inf'_const]
    have hcov := hy.cover (binP (n0 := n0) c) hU (univ.filter (fun o : WOwner n n0 => o.2.val < a))
    rw [hleo] at hcov
    calc (a : ℝ) ≤ ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.2.val < a), y (binP (n0 := n0) c) o :=
          hcov
      _ = ∑ j, (a : ℝ) * (tot y c j / c j) := hS
      _ = ∑ j, (a : ℝ) / c j * tot y c j := Finset.sum_congr rfl (fun j _ => by ring)

end Withholding.Skel
