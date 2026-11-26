import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L16_tri_unmatched

/-!
# Pilot lemma L26: `tri_rho_upper`

Group: triangle. Difficulty guess: medium. Uses: `tri_unmatched` (L16_tri_unmatched).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L26_tri_rho_upper.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`, 'The best level' (Lemma `lem:partial`(ii)): `Σ_(U_q) H_i = 2q+3` and `η = 1`.

**Proof hint.** `hθ i : θ * H q i ≤ p i`. Sum over `U_q` (the terms of `sumU`): `H` is `1` at `c_(L_0)`,
`1/(q+1)` at `a_(L_q)`, `1` at `b_(L_q)`, and `1/(q+1) + 1 + 1` for each `k`
(`simp [H]`). So `θ·(2q+3) ≤ sumU q p ≤ 1` (`tri_unmatched`; the sum over `k` by
`Finset.sum_le_sum`, `Finset.mul_sum`, `Finset.sum_const`). Finish with `le_div_iff₀` (`2q+3 > 0`),
`field_simp`, `linarith`. -/
theorem tri_rho_upper {q : ℕ} (θ : ℚ) (p : Player (Lab q) → ℚ) (hp : p ∈ (Mq q).core)
    (hθ : Protected (H q) θ p) : θ ≤ 1 / (2 * (q : ℚ) + 3) := by
  have hU := tri_unmatched hp
  have hq : ((q : ℚ) + 1) ≠ 0 := by positivity
  set c : ℚ := 1 / ((q : ℚ) + 1) with hc_def
  have hc : ((q : ℚ) + 1) * c = 1 := by
    rw [hc_def]
    field_simp
  have eH1 : H q (2, Lab.L 0) = 1 := by simp [H]
  have eH2 : H q (0, Lab.L (Fin.last q)) = c := by simp [H, hc_def]
  have eH3 : H q (1, Lab.L (Fin.last q)) = 1 := by simp [H]
  have hk : ∀ k : Fin q, θ * (c + 2) ≤ p (0, Lab.R k) + p (1, Lab.O k) + p (2, Lab.R k) := by
    intro k
    have h1 := hθ (0, Lab.R k)
    have h2 := hθ (1, Lab.O k)
    have h3 := hθ (2, Lab.R k)
    have e1 : H q (0, Lab.R k) = c := by simp [H, hc_def]
    have e2 : H q (1, Lab.O k) = 1 := by simp [H]
    have e3 : H q (2, Lab.R k) = 1 := by simp [H]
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
  have hcq : θ * (((q : ℚ) + 1) * c) = θ := by
    rw [hc]
    ring
  have hsum : θ * (2 * (q : ℚ) + 3) ≤ sumU q p := by
    unfold sumU
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

end TriMarket.Pilot
