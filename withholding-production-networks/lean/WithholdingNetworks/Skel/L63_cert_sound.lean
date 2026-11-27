import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L58_lemma47
import WithholdingNetworks.Skel.L61_Tcal_le_cert
import WithholdingNetworks.Skel.L62_headN_cast

/-!
# Lemma L63: `cert_sound`

Group: table. Difficulty guess: medium. Uses: `lemma47` (L58_lemma47), `Tcal_le_cert` (L61_Tcal_le_cert), `headN_cast` (L62_headN_cast).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Soundness of the Table 2 certificate check `certOK` (Appendix G, `app:numerics`, l. 2245–2253).

**Proof hint.** Unfold `certOK` (`Bool.and_eq_true`, `decide_eq_true_iff`) to get the natural-number facts. `m = d0 g > d0` (`g ≥ 2`). With `α = 1/g`, `Aval d0 m / α = A g = λ` (cast of the `ℕ` value `A`; `Nat.cast_sub`). `headN_cast` turns `n1 Zn ≤ k L1` into `n1 ≤ k p_0` and `nb Zn ≤ k L2` into `nb ≤ k(p_0 + p_1)` (`ph`, `Zsum`, `div` arithmetic). `lemma47` and `Tcal_le_cert` give `κ ≥ A/((1+1/g) U)`, and the last natural-number inequality (cast to `ℝ`, divide by `Uden = 10^{5nb}`) is `v (1+1/g) U ≤ A`. -/
theorem cert_sound (d0 g k n1 nb vnum vden : ℕ) [NeZero k] (h : certOK d0 g k n1 nb vnum vden = true)
    (y : (Fin k × Fin (d0 * g) → ℝ) → Fin k × Fin (d0 * g) → ℝ) (κ : ℝ)
    (hy : AdmissibleS leoS y) (hf : FactorS leoS y κ) : (vnum : ℝ) / vden ≤ κ := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  set A := (d0 + 1) * (d0 * g) - d0 ^ 2 with hA_def
  set lam := A * g with hlam_def
  have hd0 : 1 ≤ d0 := h1
  have hg2 : 2 ≤ g := h2
  have hmg : d0 * 2 ≤ d0 * g := Nat.mul_le_mul_left d0 hg2
  have hm : d0 < d0 * g := by omega
  have hdm : d0 ^ 2 ≤ (d0 + 1) * (d0 * g) := by nlinarith
  have hAcast : Aval d0 (d0 * g) = (A : ℝ) := by
    unfold Aval
    rw [hA_def, Nat.cast_sub hdm]
    push_cast
    ring
  have hgR : (0 : ℝ) < g := by positivity
  have hα : (0 : ℝ) < 1 / (g : ℝ) := by positivity
  have hmR : (d0 : ℝ) + 1 ≤ ((d0 * g : ℕ) : ℝ) := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0
  have hA0 : (0 : ℝ) < A := by
    rw [← hAcast]
    unfold Aval
    nlinarith [mul_le_mul_of_nonneg_left hmR (by positivity : (0 : ℝ) ≤ (d0 : ℝ) + 1)]
  have hlamR : (lam : ℝ) = (A : ℝ) * g := by rw [hlam_def]; push_cast; ring
  have hlamPos : (0 : ℝ) < (lam : ℝ) := by rw [hlamR]; positivity
  have hdiv : Aval d0 (d0 * g) / (1 / (g : ℝ)) = (lam : ℝ) := by
    rw [hAcast, hlamR]
    field_simp
  have hL47 := lemma47 d0 hd0 hm h3 (1 / (g : ℝ)) hα y κ hy hf
  rw [hdiv, hAcast] at hL47
  have hF : (0 : ℝ) < (d0.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hZ : 0 < Zsum d0 (lam : ℝ) := by
    unfold Zsum
    exact Finset.sum_pos (fun i _ => div_pos (pow_pos hlamPos _) (Nat.cast_pos.2 (Nat.factorial_pos _)))
      ⟨0, by simp⟩
  have hc6 : (n1 : ℝ) * ((d0.factorial : ℝ) * Zsum d0 (lam : ℝ)) ≤ k * (d0.factorial : ℝ) := by
    have c := (Nat.cast_le (α := ℝ)).2 h6
    push_cast at c
    rw [headN_cast d0 lam (d0 + 1) le_rfl, headN_cast d0 lam 1 (by omega)] at c
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at c
    unfold Zsum
    linarith
  have hph0 : ph d0 (lam : ℝ) 0 = 1 / Zsum d0 (lam : ℝ) := by
    unfold ph; simp
  have h1' : (n1 : ℝ) ≤ k * ph d0 (lam : ℝ) 0 := by
    rw [hph0]
    have h' : (d0.factorial : ℝ) * ((n1 : ℝ) * Zsum d0 (lam : ℝ)) ≤ (d0.factorial : ℝ) * k := by
      linarith [hc6]
    have h'' := le_of_mul_le_mul_left h' hF
    rw [mul_one_div, le_div_iff₀ hZ]
    linarith
  have hc7 : (nb : ℝ) * ((d0.factorial : ℝ) * Zsum d0 (lam : ℝ))
      ≤ k * ((d0.factorial : ℝ) * (1 + (lam : ℝ))) := by
    have c := (Nat.cast_le (α := ℝ)).2 h7
    push_cast at c
    have hr2 : ∑ h ∈ range 2, (lam : ℝ) ^ h / (h.factorial : ℝ) = 1 + (lam : ℝ) := by
      simp [Finset.sum_range_succ]
    rw [headN_cast d0 lam (d0 + 1) le_rfl, headN_cast d0 lam 2 (by omega), hr2] at c
    unfold Zsum
    linarith
  have hph01 : ph d0 (lam : ℝ) 0 + ph d0 (lam : ℝ) 1 = (1 + (lam : ℝ)) / Zsum d0 (lam : ℝ) := by
    unfold ph
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
    ring
  have h2' : (nb : ℝ) ≤ k * (ph d0 (lam : ℝ) 0 + ph d0 (lam : ℝ) 1) := by
    rw [hph01, ← mul_div_assoc, le_div_iff₀ hZ]
    have h' : (d0.factorial : ℝ) * ((nb : ℝ) * Zsum d0 (lam : ℝ))
        ≤ (d0.factorial : ℝ) * (k * (1 + (lam : ℝ))) := by
      linarith [hc7]
    exact le_of_mul_le_mul_left h' hF
  have hTc := Tcal_le_cert (k := k) d0 (d0 * g) hd0 hm (lam : ℝ) hlamPos n1 nb h1' h2'
  have hTl := (Tcal_le (k := k) d0 (d0 * g) hm (lam : ℝ) hlamPos).1
  rw [Nat.cast_mul d0 g] at hTc hTl
  have hm1 : (1 : ℝ) ≤ (d0 : ℝ) * g := by
    have h' : (1 : ℕ) ≤ d0 * g := by omega
    exact_mod_cast h'
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (d0 : ℝ) * g + ((d0 : ℝ) * g - 1) *
      ((36788 / 100000 : ℝ) ^ n1 + ((d0 : ℝ) - 1) * (36788 / 100000 : ℝ) ^ nb) := ⟨_, rfl⟩
  have hTcU : Tcal d0 (d0 * g) k (lam : ℝ) ≤ U := by rw [hU]; exact hTc
  have hTpos : (0 : ℝ) < Tcal d0 (d0 * g) k (lam : ℝ) := by
    linarith
  have hUpos : (0 : ℝ) < U := lt_of_lt_of_le hTpos hTcU
  have e1 : (36788 / 100000 : ℝ) ^ n1 * 100000 ^ nb = 36788 ^ n1 * 100000 ^ (nb - n1) := by
    have hsp : (100000 : ℝ) ^ nb = 100000 ^ n1 * 100000 ^ (nb - n1) := by
      rw [← pow_add]; congr 1; omega
    rw [div_pow, hsp]
    field_simp
  have e2 : (36788 / 100000 : ℝ) ^ nb * 100000 ^ nb = 36788 ^ nb := by
    rw [div_pow]
    field_simp
  have hUeq : U * 100000 ^ nb = (d0 : ℝ) * g * 100000 ^ nb
      + ((d0 : ℝ) * g - 1) * (36788 ^ n1 * 100000 ^ (nb - n1) + ((d0 : ℝ) - 1) * 36788 ^ nb) := by
    rw [hU]
    linear_combination ((d0 : ℝ) * g - 1) * e1 + ((d0 : ℝ) * g - 1) * ((d0 : ℝ) - 1) * e2
  have h8R : (vnum : ℝ) * ((g : ℝ) + 1) * ((d0 : ℝ) * g * 100000 ^ nb
      + ((d0 : ℝ) * g - 1) * (36788 ^ n1 * 100000 ^ (nb - n1) + ((d0 : ℝ) - 1) * 36788 ^ nb))
      ≤ (A : ℝ) * g * vden * 100000 ^ nb := by
    have c := (Nat.cast_le (α := ℝ)).2 h8
    push_cast [Nat.cast_sub (show 1 ≤ d0 * g by omega), Nat.cast_sub hd0] at c
    rw [hlamR] at c
    linarith [c]
  have hvpos : (0 : ℝ) < vden := by exact_mod_cast h5
  have hv : (vnum : ℝ) / vden * ((1 + 1 / (g : ℝ)) * U) ≤ (A : ℝ) := by
    have hvd : (vden : ℝ) ≠ 0 := hvpos.ne'
    have hgne : (g : ℝ) ≠ 0 := hgR.ne'
    have hUd : (100000 : ℝ) ^ nb ≠ 0 := by positivity
    have key : (vnum : ℝ) / vden * ((1 + 1 / (g : ℝ)) * U)
        = (vnum * ((g : ℝ) + 1) * (U * 100000 ^ nb)) / (vden * g * 100000 ^ nb) := by
      field_simp
    rw [key, hUeq, div_le_iff₀ (mul_pos (mul_pos hvpos hgR) (by positivity))]
    linarith [h8R]
  have hpos1 : (0 : ℝ) < 1 + 1 / (g : ℝ) := by positivity
  have hmono : (A : ℝ) / ((1 + 1 / (g : ℝ)) * U)
      ≤ (A : ℝ) / ((1 + 1 / (g : ℝ)) * Tcal d0 (d0 * g) k (lam : ℝ)) :=
    div_le_div_of_nonneg_left hA0.le (mul_pos hpos1 hTpos) (mul_le_mul_of_nonneg_left hTcU hpos1.le)
  have hfin : (vnum : ℝ) / vden ≤ (A : ℝ) / ((1 + 1 / (g : ℝ)) * U) := by
    rw [le_div_iff₀ (mul_pos hpos1 hUpos)]
    exact hv
  linarith [hfin, hmono, hL47.1]

end Withholding.Skel
