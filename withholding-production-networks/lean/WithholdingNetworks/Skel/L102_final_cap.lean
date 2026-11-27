import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L98_dp_bin
import WithholdingNetworks.Skel.L93_sym_swapRes
import WithholdingNetworks.Skel.L100_long_cap

/-!
# Lemma L102: `final_cap`

Group: wp. Difficulty guess: easy. Uses: `dp_bin` (L98_dp_bin), `sym_swapRes` (L93_sym_swapRes), `long_cap` (L100_long_cap).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- End of the diagonal (paper l. 1745–1747: `ζ` nondecreasing and `ζ(1) = ϖ(1) ≤ D`).

**Proof hint.** `dp_bin` raises resource `1` from `s` to `N+s` (`update (cvec (N+s) s M) 1 (N+s) = cvec (N+s) (N+s) M`); at the balanced profile `tot_1 = tot_0` (`sym_swapRes`, equal counts); `long_cap` with `A = B = N+s`. -/
theorem final_cap {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (hs : IsSym y) (N s M : ℕ) (hNs : 1 ≤ N + s) (hNM : N + s < M) (hM : M ≤ n0) :
    tot y (cvec (N + s) s M) 1 ≤ (κ - 1) / (n + 1) * (N + s) * M / ((M : ℝ) - (N + s)) := by
  have hcle : ∀ j, cvec (n := n) (N + s) s M j ≤ n0 := fun j => by
    unfold cvec; split_ifs <;> omega
  have hdp := dp_bin y κ hy (cvec (N + s) s M) hcle 1 (N + s) (by simp [cvec]) (by omega)
  have hupd : Function.update (cvec (n := n) (N + s) s M) 1 (N + s) = cvec (N + s) (N + s) M := by
    funext j
    by_cases hj : j = 1
    · subst hj; simp [cvec]
    · simp [cvec, hj]
  rw [hupd] at hdp
  have hcleN : ∀ j, cvec (n := n) (N + s) (N + s) M j ≤ n0 := fun j => by
    unfold cvec; split_ifs <;> omega
  have hc10 : cvec (n := n) (N + s) (N + s) M 1 = cvec (n := n) (N + s) (N + s) M 0 := by
    simp [cvec]
  have hpos : 0 < N + s := by omega
  have hsym : tot y (cvec (n := n) (N + s) (N + s) M) 1 = tot y (cvec (n := n) (N + s) (N + s) M) 0 := by
    rw [tot_sym y hs _ 1 (hcleN 1) ⟨0, by omega⟩ (by simp [cvec]; omega),
      tot_sym y hs _ 0 (hcleN 0) ⟨0, by omega⟩ (by simp [cvec]; omega), hc10,
      sym_swapRes y hs _ 1 0 hc10]
  have hlong := long_cap y κ hy hs (N + s) (N + s) M le_rfl (by omega) (by omega) hNs hM
  push_cast at hlong
  linarith [hdp, hsym, hlong]

end Withholding.Skel
