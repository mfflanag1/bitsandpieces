import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L98_dp_bin
import WithholdingNetworks.Skel.L93_sym_swapRes
import WithholdingNetworks.Skel.L94_tot_sym
import WithholdingNetworks.Skel.L97_cover_bin
import WithholdingNetworks.Skel.L96_budget_bin

/-!
# Lemma L100: `long_cap`

Group: wp. Difficulty guess: medium. Uses: `dp_bin` (L98_dp_bin), `sym_swapRes` (L93_sym_swapRes), `tot_sym` (L94_tot_sym), `cover_bin` (L97_cover_bin), `budget_bin` (L96_budget_bin).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Lemma B.2, eq. (`dim:prelimit-cap`): the expenditure on the long resource is at most `D B M/(M-B)`, `D = (κ-1)/(r-1)`.

**Proof hint.** Paper l. 1617–1628. Raise resource `0` from `A` to `M` (`dp_bin`, `update (cvec A B M) 0 M = cvec M B M`). At `cvec M B M` all resources `j ≠ 1` have count `M`, so `tot_j = tot_0 =: t` (`sym_swapRes`, `tot_sym`). Coverage with `a = B` (`cover_bin`): `B ≤ tot_1 + (n+1)(B/M) t`. Budget (`budget_bin`, min count `B`): `tot_1 + (n+1) t ≤ κB`. Subtract: `(n+1) t (1 - B/M) ≤ (κ-1) B`. -/
theorem long_cap {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (hs : IsSym y) (A B M : ℕ) (hBA : B ≤ A) (hAM : A ≤ M) (hBM : B < M) (hB : 1 ≤ B)
    (hM : M ≤ n0) :
    tot y (cvec A B M) 0 ≤ (κ - 1) / (n + 1) * B * M / ((M : ℝ) - B) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hcle : ∀ j, cvec (n := n) A B M j ≤ n0 := fun j => by unfold cvec; split_ifs <;> omega
  have hdp := dp_bin y κ hy (cvec A B M) hcle 0 M (by simp [cvec, hAM]) hM
  have hupd : Function.update (cvec (n := n) A B M) 0 M = cvec M B M := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [cvec]
    · simp [cvec, hj]
  rw [hupd] at hdp
  have hcleM : ∀ j, cvec (n := n) M B M j ≤ n0 := fun j => by unfold cvec; split_ifs <;> omega
  have hcj0 : cvec (n := n) M B M 0 = M := by simp [cvec]
  have hcj1 : cvec (n := n) M B M 1 = B := by simp [cvec]
  have hcj : ∀ j, j ≠ 1 → cvec (n := n) M B M j = M := fun j hj => by
    unfold cvec; split_ifs <;> simp_all
  have hpos : ∀ j, 0 < cvec (n := n) M B M j := fun j => by unfold cvec; split_ifs <;> omega
  have hsame : ∀ j j', cvec (n := n) M B M j = cvec (n := n) M B M j' →
      tot y (cvec (n := n) M B M) j = tot y (cvec (n := n) M B M) j' := by
    intro j j' h
    have ho : (⟨0, by omega⟩ : Fin n0).val < cvec (n := n) M B M j := by
      simp only; exact hpos j
    have ho' : (⟨0, by omega⟩ : Fin n0).val < cvec (n := n) M B M j' := by
      simp only; exact hpos j'
    rw [tot_sym y hs _ j (hcleM j) ⟨0, by omega⟩ ho, tot_sym y hs _ j' (hcleM j') ⟨0, by omega⟩ ho',
      ← h, sym_swapRes y hs _ j j' h]
  have hall : ∀ j, j ≠ 1 → tot y (cvec (n := n) M B M) j = tot y (cvec (n := n) M B M) 0 :=
    fun j hj => hsame j 0 (by rw [hcj j hj, hcj0])
  have hgen : ∀ f : Fin (n + 2) → ℝ, (∀ j, j ≠ 1 → f j = f 0) → ∑ j, f j = f 1 + ((n : ℝ) + 1) * f 0 := by
    intro f hf
    rw [← Finset.add_sum_erase univ f (mem_univ 1),
      Finset.sum_congr rfl (fun j hj => hf j (ne_of_mem_erase hj)), Finset.sum_const,
      Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hcov := cover_bin y κ hy hs (cvec (n := n) M B M) hcleM B
    (fun j => by unfold cvec; split_ifs <;> omega)
  have hcovS := hgen (fun j => (B : ℝ) / ((cvec (n := n) M B M j : ℕ) : ℝ) * tot y (cvec (n := n) M B M) j)
    (fun j hj => by rw [hcj j hj, hcj0, hall j hj])
  rw [hcj1, hcj0, div_self hBr.ne', one_mul] at hcovS
  have hbud := budget_bin y κ hy (cvec (n := n) M B M) hcleM
  have hinf : univ.inf' univ_nonempty (fun j : Fin (n + 2) => ((cvec (n := n) M B M j : ℕ) : ℝ)) = B := by
    apply le_antisymm
    · have := Finset.inf'_le (fun j : Fin (n + 2) => ((cvec (n := n) M B M j : ℕ) : ℝ))
        (mem_univ (1 : Fin (n + 2)))
      simp only [hcj1] at this
      exact_mod_cast this
    · apply Finset.le_inf'
      intro j _
      unfold cvec
      split_ifs <;> simp [hBM.le]
  rw [hinf] at hbud
  have hbudS := hgen (fun j => tot y (cvec (n := n) M B M) j) (fun j hj => hall j hj)
  rw [hbudS] at hbud
  have hBMr : (B : ℝ) < M := by exact_mod_cast hBM
  have hMB : (0 : ℝ) < (M : ℝ) - B := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hC : (B : ℝ) ≤ tot y (cvec (n := n) M B M) 1 + ((n : ℝ) + 1) * ((B : ℝ) / M * tot y (cvec (n := n) M B M) 0) := by
    linarith [hcov, hcovS]
  have h1 : (B : ℝ) * M ≤ tot y (cvec (n := n) M B M) 1 * M + ((n : ℝ) + 1) * (B * tot y (cvec (n := n) M B M) 0) := by
    have := mul_le_mul_of_nonneg_right hC hMr.le
    have e : ((n : ℝ) + 1) * ((B : ℝ) / M * tot y (cvec (n := n) M B M) 0) * M
        = ((n : ℝ) + 1) * (B * tot y (cvec (n := n) M B M) 0) := by
      field_simp
    linarith [this, e]
  have h2 : tot y (cvec (n := n) M B M) 1 * M + ((n : ℝ) + 1) * tot y (cvec (n := n) M B M) 0 * M
      ≤ κ * B * M := by
    have := mul_le_mul_of_nonneg_right hbud hMr.le
    linarith
  have key : ((n : ℝ) + 1) * tot y (cvec (n := n) M B M) 0 * ((M : ℝ) - B) ≤ (κ - 1) * B * M := by
    linarith [h1, h2]
  refine le_trans hdp ?_
  rw [le_div_iff₀ hMB]
  have e2 : (κ - 1) / ((n : ℝ) + 1) * B * M = ((κ - 1) * B * M) / ((n : ℝ) + 1) := by ring
  rw [e2, le_div_iff₀ hn1]
  linarith [key]

end Withholding.Skel
