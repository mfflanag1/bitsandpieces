import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L26_tri_unmatchedR

/-!
# Gaps lemma L31: `tri_rho_upperR`

Group: realtri. Difficulty guess: medium. Uses: `tri_unmatchedR` (L26_tri_unmatchedR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L31_tri_rho_upperR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:rho-triangle`, the best level, over `ℝ`: `Σ_(U_q) H_i = 2q+3`, `η = 1`, so `θ ≤ 1/(2q+3)`.

**Proof hint.** Copy the proof of `tri_rho_upper` (L26) with `tri_unmatchedR`; `castR (H q) i` evaluates by `simp [castR, H]`. -/
theorem tri_rho_upperR {q : ℕ} (θ : ℝ) (p : Player (Lab q) → ℝ) (hp : p ∈ (Mq q).coreR)
    (hθ : ProtectedR (castR (H q)) θ p) : θ ≤ 1 / (2 * (q : ℝ) + 3) := by
  have hU := tri_unmatchedR hp
  have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
  set c : ℝ := 1 / ((q : ℝ) + 1) with hc_def
  have hc : ((q : ℝ) + 1) * c = 1 := by
    rw [hc_def]
    field_simp
  have eH1 : castR (H q) (2, Lab.L 0) = 1 := by simp [castR, H]
  have eH2 : castR (H q) (0, Lab.L (Fin.last q)) = c := by simp [castR, H, hc_def]
  have eH3 : castR (H q) (1, Lab.L (Fin.last q)) = 1 := by simp [castR, H]
  have hk : ∀ k : Fin q, θ * (c + 2) ≤ p (0, Lab.R k) + p (1, Lab.O k) + p (2, Lab.R k) := by
    intro k
    have h1 := hθ (0, Lab.R k)
    have h2 := hθ (1, Lab.O k)
    have h3 := hθ (2, Lab.R k)
    have e1 : castR (H q) (0, Lab.R k) = c := by simp [castR, H, hc_def]
    have e2 : castR (H q) (1, Lab.O k) = 1 := by simp [castR, H]
    have e3 : castR (H q) (2, Lab.R k) = 1 := by simp [castR, H]
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    linarith
  have hsumk := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin q))) => hk k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumk
  have h1 := hθ (2, Lab.L 0)
  rw [eH1] at h1
  have h2 := hθ (0, Lab.L (Fin.last q))
  rw [eH2] at h2
  have h3 := hθ (1, Lab.L (Fin.last q))
  rw [eH3] at h3
  have hcq : θ * (((q : ℝ) + 1) * c) = θ := by
    rw [hc]
    ring
  have hsum : θ * (2 * (q : ℝ) + 3) ≤ sumUR q p := by
    unfold sumUR
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

end TriMarket.Gaps
