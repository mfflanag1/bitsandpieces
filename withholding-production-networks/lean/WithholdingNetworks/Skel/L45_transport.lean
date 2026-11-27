import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L43_mu_raise
import WithholdingNetworks.Skel.L44_reindex_raise
import WithholdingNetworks.Skel.L42_mu_facts

/-!
# Lemma L45: `transport`

Group: hier. Difficulty guess: medium. Uses: `mu_raise` (L43_mu_raise), `reindex_raise` (L44_reindex_raise), `mu_facts` (L42_mu_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `E[Σ_{type h} low payments/(m-h)] ≤ (1/λ) E[Σ_{type h+1} high payments]` for `h < d0` (the transport inequality before eq. (`eq:weighted-cover`) is averaged, paper l. 1939–1950).

**Proof hint.** Swap to `Σ_j` (`sum_comm`). For fixed `j`, `Σ_H μ(H)[|H j|=h] Σ_{o∉H j} x H j o ≤ Σ_H μ(H)[..] Σ_{o∉H j} x (raise H j o) j o` (`hdp`, `μ ≥ 0`) `= ((m-h)/λ) Σ_H Σ_{o∉H j}[..] μ(raise H j o) x (raise H j o) j o` (`mu_raise`) `= ((m-h)/λ) Σ_{H'} Σ_{o∈H' j}[|H' j| = h+1] μ(H') x H' j o` (`reindex_raise`). Divide by `m - h > 0`. -/
theorem transport {k : ℕ} (d0 m : ℕ) (hm : d0 < m) (lam : ℝ) (hlam : 0 < lam)
    (x : Cfg k m → Fin k → Fin m → ℝ)
    (hdp : ∀ H j o, o ∉ H j → x H j o ≤ x (raise H j o) j o) (h : ℕ) (hh : h < d0) :
    ∑ H : Cfg k m, mu d0 m lam H *
        ∑ j ∈ univ.filter (fun j => (H j).card = h), lowS (x H j) (H j) / ((m : ℝ) - h) ≤
      (1 / lam) * ∑ H : Cfg k m, mu d0 m lam H *
        ∑ j ∈ univ.filter (fun j => (H j).card = h + 1), highS (x H j) (H j) := by
  obtain ⟨hnn, -, -⟩ := mu_facts (k := k) d0 m hm lam hlam
  have hm' : (h : ℝ) < m := by exact_mod_cast (show h < m by omega)
  have hmh : (0 : ℝ) < (m : ℝ) - h := sub_pos.2 hm'
  have hsplit : ∀ (j : Fin k) (H : Cfg k m),
      ∑ o ∈ H j, (if (H j).card = h + 1 then mu d0 m lam H * x H j o else 0) =
        (if (H j).card = h + 1 then mu d0 m lam H * highS (x H j) (H j) else 0) := by
    intro j H
    by_cases hP : (H j).card = h + 1
    · simp [hP, highS, Finset.mul_sum]
    · simp [hP]
  have hj_le : ∀ j : Fin k,
      ∑ H : Cfg k m, (if (H j).card = h then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h) else 0) ≤
        (1 / lam) * ∑ H : Cfg k m,
          (if (H j).card = h + 1 then mu d0 m lam H * highS (x H j) (H j) else 0) := by
    intro j
    have step1 : ∀ H : Cfg k m,
        (if (H j).card = h then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h) else 0) ≤
          ∑ o ∈ univ \ H j, (1 / lam) *
            (if (H j).card = h then mu d0 m lam (raise H j o) * x (raise H j o) j o else 0) := by
      intro H
      by_cases hH : (H j).card = h
      · simp only [hH, ite_true]
        unfold lowS
        calc mu d0 m lam H * (∑ o ∈ univ \ H j, x H j o) / ((m : ℝ) - h)
            = ∑ o ∈ univ \ H j, mu d0 m lam H / ((m : ℝ) - h) * x H j o := by
              rw [Finset.mul_sum, Finset.sum_div]
              exact Finset.sum_congr rfl fun o _ => by ring
          _ ≤ ∑ o ∈ univ \ H j, (1 / lam) * (mu d0 m lam (raise H j o) * x (raise H j o) j o) :=
              Finset.sum_le_sum fun o ho => by
                have ho' : o ∉ H j := (Finset.mem_sdiff.1 ho).2
                have hlt : (H j).card < d0 := by omega
                have hq : mu d0 m lam H / ((m : ℝ) - h) = (1 / lam) * mu d0 m lam (raise H j o) := by
                  have hne : (m : ℝ) - h ≠ 0 := hmh.ne'
                  have hl : lam ≠ 0 := hlam.ne'
                  rw [mu_raise d0 m hm lam hlam H j o ho' hlt, hH]
                  field_simp
                  try ring
                calc mu d0 m lam H / ((m : ℝ) - h) * x H j o
                    ≤ mu d0 m lam H / ((m : ℝ) - h) * x (raise H j o) j o :=
                      mul_le_mul_of_nonneg_left (hdp H j o ho') (div_nonneg (hnn H) hmh.le)
                  _ = (1 / lam) * (mu d0 m lam (raise H j o) * x (raise H j o) j o) := by
                      rw [hq]; ring
      · simp [hH]
    have hr := reindex_raise j h (fun H' o => mu d0 m lam H' * x H' j o)
    calc ∑ H : Cfg k m, (if (H j).card = h then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h) else 0)
        ≤ ∑ H : Cfg k m, ∑ o ∈ univ \ H j, (1 / lam) *
            (if (H j).card = h then mu d0 m lam (raise H j o) * x (raise H j o) j o else 0) :=
          Finset.sum_le_sum fun H _ => step1 H
      _ = (1 / lam) * ∑ H : Cfg k m, ∑ o ∈ univ \ H j,
            (if (H j).card = h then mu d0 m lam (raise H j o) * x (raise H j o) j o else 0) := by
          simp only [Finset.mul_sum]
      _ = (1 / lam) * ∑ H : Cfg k m, ∑ o ∈ H j,
            (if (H j).card = h + 1 then mu d0 m lam H * x H j o else 0) := by
          rw [hr]
      _ = (1 / lam) * ∑ H : Cfg k m,
            (if (H j).card = h + 1 then mu d0 m lam H * highS (x H j) (H j) else 0) := by
          simp only [hsplit j]
  have hL : ∀ H : Cfg k m, mu d0 m lam H * ∑ j ∈ univ.filter (fun j => (H j).card = h),
      lowS (x H j) (H j) / ((m : ℝ) - h) =
        ∑ j, (if (H j).card = h then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h) else 0) := by
    intro H
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hR : ∀ H : Cfg k m, mu d0 m lam H * ∑ j ∈ univ.filter (fun j => (H j).card = h + 1),
      highS (x H j) (H j) =
        ∑ j, (if (H j).card = h + 1 then mu d0 m lam H * highS (x H j) (H j) else 0) := by
    intro H
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun H _ => hL H, Finset.sum_congr rfl fun H _ => hR H, Finset.sum_comm]
  calc ∑ j : Fin k, ∑ H : Cfg k m, (if (H j).card = h then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h) else 0)
      ≤ ∑ j : Fin k, (1 / lam) * ∑ H : Cfg k m,
          (if (H j).card = h + 1 then mu d0 m lam H * highS (x H j) (H j) else 0) :=
        Finset.sum_le_sum fun j _ => hj_le j
    _ = (1 / lam) * ∑ H : Cfg k m, ∑ j : Fin k,
          (if (H j).card = h + 1 then mu d0 m lam H * highS (x H j) (H j) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]

end Withholding.Skel
