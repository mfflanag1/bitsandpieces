import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L46_low_le_high
import WithholdingNetworks.Skel.L42_mu_facts

/-!
# Lemma L47: `hierarchy`

Group: hier. Difficulty guess: medium. Uses: `low_le_high` (L46_low_le_high), `mu_facts` (L42_mu_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The counting argument of Lemma 4.7 and of Appendix E in abstract form: `A ≤ max{1+α, c} κ E T` (eq. `dag:transport`; `c = 0` gives Lemma 4.7).

**Proof hint.** Average `hcov` with the weights `μ` (`μ ≥ 0`, `Σμ = 1`; off the support `μ = 0`, `mu_facts`): `A ≤ A E[Σ_{<d0} Low/(m-h)] + E[Σ_{=d0}(Low+High)] + c E Q`. Bound the first term by `low_le_high`. Since `Low_j + High_j = Σ_o x H j o` (`lowS`, `highS`, `sum_sdiff`), `α Σ_j High_j + Σ_{j : =d0}(Low_j+High_j) ≤ (1+α) Σ_j Σ_o x H j o` (all `x ≥ 0`). Then `(1+α)E[Σx] + cE[Q] ≤ max(1+α,c)(E[Σx] + E[Q]) ≤ max(1+α,c) κ E[Tf]` by `hbud` (again only on the support). -/
theorem hierarchy {k : ℕ} (d0 m : ℕ) (hm : d0 < m) (α : ℝ) (hα : 0 < α)
    (x : Cfg k m → Fin k → Fin m → ℝ) (Q Tf : Cfg k m → ℝ) (c κ : ℝ) (hc : 0 ≤ c)
    (hx : ∀ H j o, 0 ≤ x H j o) (hQ : ∀ H, 0 ≤ Q H)
    (hcov : ∀ H : Cfg k m, (∀ j, (H j).card ≤ d0) →
      Aval d0 m ≤ Aval d0 m * ∑ j ∈ univ.filter (fun j => (H j).card < d0),
          lowS (x H j) (H j) / ((m : ℝ) - (H j).card) +
        ∑ j ∈ univ.filter (fun j => (H j).card = d0), (lowS (x H j) (H j) + highS (x H j) (H j)) +
        c * Q H)
    (hdp : ∀ H j o, o ∉ H j → x H j o ≤ x (raise H j o) j o)
    (hbud : ∀ H : Cfg k m, (∀ j, (H j).card ≤ d0) → ∑ j, ∑ o, x H j o + Q H ≤ κ * Tf H) :
    Aval d0 m ≤ max (1 + α) c * κ * Ex d0 m (Aval d0 m / α) Tf := by
  have hAval : 0 < Aval d0 m := by
    have hm1 : d0 + 1 ≤ m := hm
    have hm2 : (d0 : ℝ) + 1 ≤ m := by exact_mod_cast hm1
    unfold Aval
    nlinarith [(Nat.cast_nonneg d0 : (0 : ℝ) ≤ d0)]
  have hL46 := low_le_high d0 m hm α hα x hx hdp
  set lam := Aval d0 m / α with hlamdef
  have hlam : 0 < lam := div_pos hAval hα
  obtain ⟨hnn, hsum, hsupp⟩ := mu_facts (k := k) d0 m hm lam hlam
  have hXnn : ∀ H : Cfg k m, 0 ≤ ∑ j, ∑ o, x H j o := fun H =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun o _ => hx H j o
  have hsplit : ∀ (H : Cfg k m) (j : Fin k),
      lowS (x H j) (H j) + highS (x H j) (H j) = ∑ o, x H j o := fun H j =>
    Finset.sum_sdiff (Finset.subset_univ (H j))
  have hHi : ∀ H : Cfg k m, ∑ j, highS (x H j) (H j) ≤ ∑ j, ∑ o, x H j o := fun H => by
    calc ∑ j, highS (x H j) (H j)
        ≤ ∑ j, (lowS (x H j) (H j) + highS (x H j) (H j)) := Finset.sum_le_sum fun j _ => by
          have : 0 ≤ lowS (x H j) (H j) := Finset.sum_nonneg fun o _ => hx H j o
          linarith
      _ = ∑ j, ∑ o, x H j o := Finset.sum_congr rfl fun j _ => hsplit H j
  have hD : ∀ H : Cfg k m, ∑ j ∈ univ.filter (fun j => (H j).card = d0),
      (lowS (x H j) (H j) + highS (x H j) (H j)) ≤ ∑ j, ∑ o, x H j o := fun H => by
    calc ∑ j ∈ univ.filter (fun j => (H j).card = d0), (lowS (x H j) (H j) + highS (x H j) (H j))
        ≤ ∑ j, (lowS (x H j) (H j) + highS (x H j) (H j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
            add_nonneg (Finset.sum_nonneg fun o _ => hx H j o) (Finset.sum_nonneg fun o _ => hx H j o)
      _ = ∑ j, ∑ o, x H j o := Finset.sum_congr rfl fun j _ => hsplit H j
  have hS1 : Aval d0 m = ∑ H : Cfg k m, mu d0 m lam H * Aval d0 m := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hS2 : ∀ H : Cfg k m, mu d0 m lam H * Aval d0 m ≤ mu d0 m lam H * (Aval d0 m *
      ∑ j ∈ univ.filter (fun j => (H j).card < d0), lowS (x H j) (H j) / ((m : ℝ) - (H j).card) +
        ∑ j ∈ univ.filter (fun j => (H j).card = d0), (lowS (x H j) (H j) + highS (x H j) (H j)) +
        c * Q H) := by
    intro H
    by_cases hz : mu d0 m lam H = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hcov H (fun j => hsupp H hz j)) (hnn H)
  have hS3 : Aval d0 m ≤ ∑ H : Cfg k m, mu d0 m lam H * (Aval d0 m *
      ∑ j ∈ univ.filter (fun j => (H j).card < d0), lowS (x H j) (H j) / ((m : ℝ) - (H j).card) +
        ∑ j ∈ univ.filter (fun j => (H j).card = d0), (lowS (x H j) (H j) + highS (x H j) (H j)) +
        c * Q H) :=
    calc Aval d0 m = ∑ H : Cfg k m, mu d0 m lam H * Aval d0 m := hS1
      _ ≤ _ := Finset.sum_le_sum fun H _ => hS2 H
  have hsplitSum : ∑ H : Cfg k m, mu d0 m lam H * (Aval d0 m *
      ∑ j ∈ univ.filter (fun j => (H j).card < d0), lowS (x H j) (H j) / ((m : ℝ) - (H j).card) +
        ∑ j ∈ univ.filter (fun j => (H j).card = d0), (lowS (x H j) (H j) + highS (x H j) (H j)) +
        c * Q H)
      = Aval d0 m * ∑ H : Cfg k m, mu d0 m lam H *
          ∑ j ∈ univ.filter (fun j => (H j).card < d0), lowS (x H j) (H j) / ((m : ℝ) - (H j).card)
        + ∑ H : Cfg k m, mu d0 m lam H *
          ∑ j ∈ univ.filter (fun j => (H j).card = d0), (lowS (x H j) (H j) + highS (x H j) (H j))
        + c * ∑ H : Cfg k m, mu d0 m lam H * Q H := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun H _ => by ring
  have hSX : ∑ H : Cfg k m, mu d0 m lam H * ∑ j, highS (x H j) (H j) ≤
      ∑ H : Cfg k m, mu d0 m lam H * ∑ j, ∑ o, x H j o :=
    Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hHi H) (hnn H)
  have hSD : ∑ H : Cfg k m, mu d0 m lam H *
      ∑ j ∈ univ.filter (fun j => (H j).card = d0), (lowS (x H j) (H j) + highS (x H j) (H j))
      ≤ ∑ H : Cfg k m, mu d0 m lam H * ∑ j, ∑ o, x H j o :=
    Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hD H) (hnn H)
  have hfin1 : Aval d0 m ≤ (1 + α) * ∑ H : Cfg k m, mu d0 m lam H * ∑ j, ∑ o, x H j o
      + c * ∑ H : Cfg k m, mu d0 m lam H * Q H := by
    have h := hL46
    nlinarith [hS3, hsplitSum, hSX, hSD, h]
  have hM0 : 0 ≤ max (1 + α) c := le_trans (by linarith) (le_max_left _ _)
  have hterm : ∀ H : Cfg k m, mu d0 m lam H * ((1 + α) * ∑ j, ∑ o, x H j o + c * Q H) ≤
      mu d0 m lam H * (max (1 + α) c * (κ * Tf H)) := by
    intro H
    by_cases hz : mu d0 m lam H = 0
    · simp [hz]
    · have hb := hbud H (fun j => hsupp H hz j)
      have hX := hXnn H
      have hQ0 := hQ H
      have h1 : (1 + α) * ∑ j, ∑ o, x H j o ≤ max (1 + α) c * ∑ j, ∑ o, x H j o :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX
      have h2 : c * Q H ≤ max (1 + α) c * Q H :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hQ0
      have h3 : max (1 + α) c * (∑ j, ∑ o, x H j o + Q H) ≤ max (1 + α) c * (κ * Tf H) :=
        mul_le_mul_of_nonneg_left hb hM0
      have h4 : (1 + α) * ∑ j, ∑ o, x H j o + c * Q H ≤ max (1 + α) c * (κ * Tf H) := by
        nlinarith [h1, h2, h3]
      exact mul_le_mul_of_nonneg_left h4 (hnn H)
  have hfin2 : ∑ H : Cfg k m, mu d0 m lam H * ((1 + α) * ∑ j, ∑ o, x H j o + c * Q H) ≤
      ∑ H : Cfg k m, mu d0 m lam H * (max (1 + α) c * (κ * Tf H)) :=
    Finset.sum_le_sum fun H _ => hterm H
  have hfin3 : ∑ H : Cfg k m, mu d0 m lam H * ((1 + α) * ∑ j, ∑ o, x H j o + c * Q H) =
      (1 + α) * ∑ H : Cfg k m, mu d0 m lam H * ∑ j, ∑ o, x H j o
        + c * ∑ H : Cfg k m, mu d0 m lam H * Q H := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun H _ => by ring
  have hR : max (1 + α) c * κ * Ex d0 m lam Tf =
      ∑ H : Cfg k m, mu d0 m lam H * (max (1 + α) c * (κ * Tf H)) := by
    unfold Ex
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun H _ => by ring
  rw [hR]
  linarith [hfin1, hfin2, hfin3]

end Withholding.Skel
