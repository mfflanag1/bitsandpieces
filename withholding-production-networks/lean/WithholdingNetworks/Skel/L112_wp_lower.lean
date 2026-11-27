import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L90_symAvg_wpadm
import WithholdingNetworks.Skel.L91_symAvg_sym
import WithholdingNetworks.Skel.L103_wp_chain
import WithholdingNetworks.Skel.L104_kappa_ge_one
import WithholdingNetworks.Skel.L105_limit_M
import WithholdingNetworks.Skel.L107_ineq_rat
import WithholdingNetworks.Skel.L108_ineq_real
import WithholdingNetworks.Skel.L109_D_bound

/-!
# Lemma L112: `wp_lower`

Group: wp. Difficulty guess: medium. Uses: `symAvg_wpadm` (L90_symAvg_wpadm), `symAvg_sym` (L91_symAvg_sym), `wp_chain` (L103_wp_chain), `kappa_ge_one` (L104_kappa_ge_one), `limit_M` (L105_limit_M), `ineq_rat` (L107_ineq_rat), `ineq_real` (L108_ineq_real), `D_bound` (L109_D_bound).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Lemmas B.1–B.3 combined: if every institution with `n0` owners per resource admits a nonnegative covering rule that is withholding-proof for every coalition with factor `κ`, then `D = (κ-1)/(r-1)` satisfies `D > 0` and `D(2 - e^{-1/D}) ≥ 1`.

**Proof hint.** `D ≥ 0` by `kappa_ge_one` (rule for `n0 = 1`). For `N, s ≥ 1` and every `M ≥ 2s+N+1`, take the rule for `n0 = M`, symmetrise (`symAvg_wpadm`, `symAvg_sym`), and apply `wp_chain`; `limit_M` gives `s - DΣ t/(N+t) ≤ D(N+s)`. Then `ineq_rat`, `ineq_real` and `D_bound`. -/
theorem wp_lower (n : ℕ) (κ : ℝ) (h : ∀ n0 : ℕ, ∃ y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ, WPAdm y κ) :
    0 < (κ - 1) / (n + 1) ∧ 1 ≤ hW ((κ - 1) / (n + 1)) := by
  obtain ⟨y1, hy1⟩ := h 1
  have hk : 1 ≤ κ := kappa_ge_one le_rfl y1 κ hy1
  have hD0 : (0 : ℝ) ≤ (κ - 1) / (n + 1) := div_nonneg (by linarith) (by positivity)
  have hrat : ∀ N s : ℕ, 1 ≤ N → 1 ≤ s →
      (s : ℝ) - (κ - 1) / (n + 1) * ∑ t ∈ Icc 1 s, (t : ℝ) / (N + t)
        ≤ (κ - 1) / (n + 1) * (N + s) := by
    intro N s _ hs
    apply limit_M N s ((κ - 1) / (n + 1)) κ
    intro M hM
    obtain ⟨y, hy⟩ := h M
    exact wp_chain (symAvg y) κ (symAvg_wpadm y κ hy) (symAvg_sym y) N s M hs hM le_rfl
  exact D_bound ((κ - 1) / (n + 1)) hD0 (ineq_real _ (ineq_rat _ hD0 hrat))

end Withholding.Skel
