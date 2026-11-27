import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L106_harmonic_log

/-!
# Lemma L107: `ineq_rat`

Group: wp. Difficulty guess: medium. Uses: `harmonic_log` (L106_harmonic_log).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private lemma L107_aux (D : ℝ) (hD : 0 ≤ D) (N s : ℕ) (hN : 1 ≤ N) (hs : 1 ≤ s)
    (h : (s : ℝ) - D * ∑ t ∈ Icc 1 s, (t : ℝ) / (N + t) ≤ D * (N + s)) :
    (1 - D) * ((s : ℝ) / N) + D * Real.log (1 + (s : ℝ) / N) ≤ D * (1 + (s : ℝ) / N) + D / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNs : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hH := harmonic_log N s hN
  have hL1 : (0 : ℝ) < ((N : ℝ) + s + 1) / N := by positivity
  have hL2 : (0 : ℝ) < ((N : ℝ) + 1) / N := by positivity
  have e1 : Real.log (((N : ℝ) + s + 1) / ((N : ℝ) + 1))
      = Real.log (((N : ℝ) + s + 1) / N) - Real.log (((N : ℝ) + 1) / N) := by
    rw [← Real.log_div hL1.ne' hL2.ne']
    congr 1
    field_simp
  have e2 : Real.log (1 + (s : ℝ) / N) ≤ Real.log (((N : ℝ) + s + 1) / N) := by
    apply Real.log_le_log (by positivity)
    rw [show ((N : ℝ) + s + 1) / N = 1 + (s : ℝ) / N + 1 / N by field_simp]
    have : (0 : ℝ) < 1 / N := by positivity
    linarith
  have e3 : Real.log (((N : ℝ) + 1) / N) ≤ 1 / N := by
    have := Real.log_le_sub_one_of_pos hL2
    have h' : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
    linarith
  have hLb : Real.log (1 + (s : ℝ) / N) - 1 / N ≤ Real.log (((N : ℝ) + s + 1) / ((N : ℝ) + 1)) := by
    linarith
  have hmain : (1 - D) * (s : ℝ) + D * N * Real.log (((N : ℝ) + s + 1) / ((N : ℝ) + 1))
      ≤ D * (N + s) := by
    nlinarith [mul_le_mul_of_nonneg_left hH hD]
  have hdiv : (1 - D) * ((s : ℝ) / N) + D * Real.log (((N : ℝ) + s + 1) / ((N : ℝ) + 1))
      ≤ D * (1 + (s : ℝ) / N) := by
    have := div_le_div_of_nonneg_right hmain hN0.le
    have eq1 : ((1 - D) * (s : ℝ) + D * N * Real.log (((N : ℝ) + s + 1) / ((N : ℝ) + 1))) / N
        = (1 - D) * ((s : ℝ) / N) + D * Real.log (((N : ℝ) + s + 1) / ((N : ℝ) + 1)) := by
      field_simp
    have eq2 : (D * (N + s) : ℝ) / N = D * (1 + (s : ℝ) / N) := by
      field_simp
    linarith
  have hprod := mul_le_mul_of_nonneg_left hLb hD
  have hDN : D / (N : ℝ) = D * (1 / N) := by ring
  rw [hDN]
  nlinarith [hprod, hdiv]

/-- The limiting inequality at rational `x = p/q` (integrating `[tϖ/(1-t)]' ≥ (1-Dt)/(1-t)²`, paper l. 1737–1744, in discrete form).

**Proof hint.** Take `N = q u`, `s = p u` (`u ≥ 1`). `h` and `harmonic_log` (with `D ≥ 0`) give `(1-D) s + D N log((N+s+1)/(N+1)) ≤ D(N+s)`; divide by `u q`. `log((N+s+1)/(N+1)) ≥ log((N+s)/N) - log((N+1)/N) ≥ log(1 + p/q) - 1/N` (`Real.log_le_sub_one_of_pos`). So `(1-D)x + D log(1+x) ≤ D(1+x) + D/(qu)` for all `u`; let `u → ∞` (`le_of_forall_pos_lt_add`, Archimedes). -/
theorem ineq_rat (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ N s : ℕ, 1 ≤ N → 1 ≤ s → (s : ℝ) - D * ∑ t ∈ Icc 1 s, (t : ℝ) / (N + t) ≤ D * (N + s))
    (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (1 - D) * ((p : ℝ) / q) + D * Real.log (1 + (p : ℝ) / q) ≤ D * (1 + (p : ℝ) / q) := by
  by_contra hcon
  push_neg at hcon
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hepspos : 0 < (1 - D) * ((p : ℝ) / q) + D * Real.log (1 + (p : ℝ) / q)
      - D * (1 + (p : ℝ) / q) := by linarith
  set eps := (1 - D) * ((p : ℝ) / q) + D * Real.log (1 + (p : ℝ) / q)
      - D * (1 + (p : ℝ) / q) with heps
  obtain ⟨u, hu⟩ := exists_nat_gt (D / (q * eps))
  have hm : 1 ≤ u + 1 := by omega
  have hmR : (1 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hN : 1 ≤ q * (u + 1) := by
    have : 1 ≤ q := hq
    nlinarith
  have hs : 1 ≤ p * (u + 1) := by
    have : 1 ≤ p := hp
    nlinarith
  have hA := L107_aux D hD (q * (u + 1)) (p * (u + 1)) hN hs (h (q * (u + 1)) (p * (u + 1)) hN hs)
  have hx : ((p * (u + 1) : ℕ) : ℝ) / ((q * (u + 1) : ℕ) : ℝ) = (p : ℝ) / q := by
    push_cast
    exact mul_div_mul_right _ _ (by positivity)
  rw [hx] at hA
  have hD' : D / ((q * (u + 1) : ℕ) : ℝ) < eps := by
    have h1 : D < (u : ℝ) * (q * eps) := (div_lt_iff₀ (by positivity)).mp hu
    have h2 : (u : ℝ) * (q * eps) ≤ ((u + 1 : ℕ) : ℝ) * (q * eps) := by
      push_cast
      have : (0 : ℝ) < q * eps := by positivity
      nlinarith
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Withholding.Skel
