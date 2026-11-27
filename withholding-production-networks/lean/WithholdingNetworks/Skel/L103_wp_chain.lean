import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L99_wp_step
import WithholdingNetworks.Skel.L100_long_cap
import WithholdingNetworks.Skel.L101_extra_cap
import WithholdingNetworks.Skel.L102_final_cap

/-!
# Lemma L103: `wp_chain`

Group: wp. Difficulty guess: medium. Uses: `wp_step` (L99_wp_step), `long_cap` (L100_long_cap), `extra_cap` (L101_extra_cap), `final_cap` (L102_final_cap).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Discrete form of the differential inequality of Lemma B.3: telescoping `wp_step` along `c_t = (N+t, t, M-s+t)`, `t = 0, …, s`.

**Proof hint.** Proof change (the paper passes to homogeneous Lipschitz prices and differentiates). Let `E_t = tot y (cvec (N+t) t (M-s+t)) 1`, `E_0 = 0` (no reporting owner of resource `1`). `wp_step` with `A = N+t`, `B = t`, `M' = M-s+t` gives `E_{t+1} ≥ E_t + 1 - tot_0/(N+t+1) - Σ_{j≥2} tot_j/(M-s+t+1)`; bound `tot_0` by `long_cap` (`A' = N+t+1`, `B' = t+1`, `M' = M-s+t+1`, `M' - B' = M - s`) and the extras by `extra_cap`. Sum over `t < s` (`Finset.sum_range_succ`, reindex to `Icc 1 s`) and use `final_cap` for `E_s` (cast `M - s + t` as reals; `2s + N + 1 ≤ M`). -/
theorem wp_chain {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (hs : IsSym y) (N s M : ℕ) (hs1 : 1 ≤ s) (hM : 2 * s + N + 1 ≤ M) (hn0 : M ≤ n0) :
    (s : ℝ) - ∑ t ∈ Icc 1 s, ((κ - 1) / (n + 1) * t * ((M : ℝ) - s + t) / ((N + t) * ((M : ℝ) - s)) +
        κ * t / ((M : ℝ) - s + t)) ≤
      (κ - 1) / (n + 1) * (N + s) * M / ((M : ℝ) - (N + s)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ t : ℕ, a t = (κ - 1) / (n + 1) * t * ((M : ℝ) - s + t) / ((N + t) * ((M : ℝ) - s)) +
        κ * t / ((M : ℝ) - s + t) := ⟨_, fun t => rfl⟩
  rw [show (∑ t ∈ Icc 1 s, ((κ - 1) / (n + 1) * t * ((M : ℝ) - s + t) / ((N + t) * ((M : ℝ) - s)) +
        κ * t / ((M : ℝ) - s + t))) = ∑ t ∈ Icc 1 s, a t from Finset.sum_congr rfl (fun t _ => (ha t).symm)]
  have hsM : s ≤ M := by omega
  have hIn : ∀ c : Fin (n + 2) → ℕ, InUnit (binP (n := n) (n0 := n0) c) := fun c o => by
    unfold binP
    constructor <;> split_ifs <;> norm_num
  have htot_nn : ∀ c j, 0 ≤ tot y c j := fun c j => by
    unfold tot
    exact Finset.sum_nonneg (fun o _ => hy.nonneg _ (hIn c) _)
  have hMr : (M : ℝ) - s + 0 = (M : ℝ) - s := by ring
  -- one-step inequality
  have hstep : ∀ t, t + 1 ≤ s →
      tot y (cvec (n := n) (N + t) t (M - s + t)) 1 + 1 - a (t + 1)
        ≤ tot y (cvec (n := n) (N + (t + 1)) (t + 1) (M - s + (t + 1))) 1 := by
    intro t ht
    have hw := wp_step y κ hy hs (N + t) t (M - s + t) (by omega) (by omega) (by omega)
    have hl := long_cap y κ hy hs (N + t + 1) (t + 1) (M - s + t + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have he := extra_cap y κ hy (N + t + 1) (t + 1) (M - s + t + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [ha, show N + (t + 1) = N + t + 1 from rfl, show M - s + (t + 1) = M - s + t + 1 from rfl]
    push_cast [Nat.cast_sub hsM] at hw hl he ⊢
    rw [show (N : ℝ) + ((t : ℝ) + 1) = (N : ℝ) + t + 1 by ring,
      show (M : ℝ) - s + ((t : ℝ) + 1) = (M : ℝ) - s + t + 1 by ring]
    rw [show (M : ℝ) - s + t + 1 - ((t : ℝ) + 1) = (M : ℝ) - s by ring] at hl
    have hX : (κ - 1) / ((n : ℝ) + 1) * ((t : ℝ) + 1) * ((M : ℝ) - s + t + 1) / ((M : ℝ) - s)
        / ((N : ℝ) + t + 1)
        = (κ - 1) / ((n : ℝ) + 1) * ((t : ℝ) + 1) * ((M : ℝ) - s + t + 1)
          / (((N : ℝ) + t + 1) * ((M : ℝ) - s)) := by rw [div_div, mul_comm ((M : ℝ) - s)]
    have h0 := div_le_div_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ (N : ℝ) + t + 1)
    rw [hX] at h0
    linarith [hw, h0, he]
  have hP : ∀ t, t ≤ s → (t : ℝ) - ∑ u ∈ Icc 1 t, a u
      ≤ tot y (cvec (n := n) (N + t) t (M - s + t)) 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, Nat.cast_zero, sub_zero]
      exact htot_nn _ _
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hstep t ht
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), Nat.cast_succ]
      linarith
  have hfin := hP s le_rfl
  have hMs : M - s + s = M := by omega
  rw [hMs] at hfin
  have hF := final_cap y κ hy hs N s M (by omega) (by omega) hn0
  linarith

end Withholding.Skel
