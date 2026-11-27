import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L45_transport
import WithholdingNetworks.Skel.L42_mu_facts

/-!
# Lemma L46: `low_le_high`

Group: hier. Difficulty guess: medium. Uses: `transport` (L45_transport), `mu_facts` (L42_mu_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Summing the transport over types: `A E[Σ_{h_j < d0} Low_j/(m-h_j)] ≤ α E[Σ_j High_j]` (`A p_h/p_{h+1} = α(h+1)`).

**Proof hint.** Split `Σ_{j : |H j| < d0}` by the value `h` of the type (`Finset.sum_fiberwise_of_maps_to` over `range d0`), apply `transport` for each `h < d0`, use `λ = A/α` so `A/λ = α`, and bound `Σ_{h<d0} Σ_{j : |H j| = h+1} High_j ≤ Σ_j High_j` (disjoint fibres, `High ≥ 0`, `μ ≥ 0`). `A > 0` since `A = d0(m - d0) + m`. -/
theorem low_le_high {k : ℕ} (d0 m : ℕ) (hm : d0 < m) (α : ℝ) (hα : 0 < α)
    (x : Cfg k m → Fin k → Fin m → ℝ) (hx : ∀ H j o, 0 ≤ x H j o)
    (hdp : ∀ H j o, o ∉ H j → x H j o ≤ x (raise H j o) j o) :
    Aval d0 m * ∑ H : Cfg k m, mu d0 m (Aval d0 m / α) H *
        ∑ j ∈ univ.filter (fun j => (H j).card < d0), lowS (x H j) (H j) / ((m : ℝ) - (H j).card) ≤
      α * ∑ H : Cfg k m, mu d0 m (Aval d0 m / α) H * ∑ j, highS (x H j) (H j) := by
  have hAval : 0 < Aval d0 m := by
    have hm1 : d0 + 1 ≤ m := hm
    have hm2 : (d0 : ℝ) + 1 ≤ m := by exact_mod_cast hm1
    unfold Aval
    nlinarith [(Nat.cast_nonneg d0 : (0 : ℝ) ≤ d0)]
  set lam := Aval d0 m / α with hlamdef
  have hlam : 0 < lam := div_pos hAval hα
  obtain ⟨hnn, -, -⟩ := mu_facts (k := k) d0 m hm lam hlam
  have hinv : Aval d0 m * (1 / lam) = α := by
    rw [hlamdef]
    have : Aval d0 m ≠ 0 := hAval.ne'
    have : α ≠ 0 := hα.ne'
    field_simp
  have hcard : ∀ (H : Cfg k m) (j : Fin k), (H j).card < m + 1 := fun H j => by
    have := Finset.card_le_univ (H j)
    simp only [Fintype.card_fin] at this
    omega
  have fiber : ∀ (N : ℕ) (H : Cfg k m) (c : ℕ → Fin k → ℝ), (∀ j, (H j).card < N) →
      ∑ h ∈ range N, ∑ j, (if (H j).card = h then c h j else 0) = ∑ j, c (H j).card j := by
    intro N H c hN
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (H j).card]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hn
      exact absurd (Finset.mem_range.2 (hN j)) hn
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ h, G h = ∑ H : Cfg k m, ∑ j : Fin k,
      (if (H j).card = h then (if h < d0 then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h) else 0)
        else 0) := ⟨_, fun h => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, ∀ h, V h = ∑ H : Cfg k m, ∑ j : Fin k,
      (if (H j).card = h then mu d0 m lam H * highS (x H j) (H j) else 0) := ⟨_, fun h => rfl⟩
  have hLHSeq : ∑ H : Cfg k m, mu d0 m lam H *
      ∑ j ∈ univ.filter (fun j => (H j).card < d0), lowS (x H j) (H j) / ((m : ℝ) - (H j).card)
        = ∑ h ∈ range (m + 1), G h := by
    calc ∑ H : Cfg k m, mu d0 m lam H *
          ∑ j ∈ univ.filter (fun j => (H j).card < d0), lowS (x H j) (H j) / ((m : ℝ) - (H j).card)
        = ∑ H : Cfg k m, ∑ j : Fin k, (if (H j).card < d0 then
            mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - (H j).card) else 0) :=
          Finset.sum_congr rfl fun H _ => by
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = ∑ H : Cfg k m, ∑ h ∈ range (m + 1), ∑ j : Fin k,
            (if (H j).card = h then (if h < d0 then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h)
              else 0) else 0) :=
          Finset.sum_congr rfl fun H _ => by
            have hf := fiber (m + 1) H
              (fun h j => if h < d0 then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h) else 0)
              (fun j => hcard H j)
            exact hf.symm
      _ = ∑ h ∈ range (m + 1), ∑ H : Cfg k m, ∑ j : Fin k,
            (if (H j).card = h then (if h < d0 then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h)
              else 0) else 0) := Finset.sum_comm
      _ = ∑ h ∈ range (m + 1), G h := Finset.sum_congr rfl fun h _ => (hG h).symm
  have hVnn : ∀ h, 0 ≤ V h := fun h => by
    rw [hV h]
    refine Finset.sum_nonneg fun H _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (hnn H) (Finset.sum_nonneg fun o _ => hx H j o)
    · exact le_rfl
  have hGle : ∀ h, G h ≤ (1 / lam) * V (h + 1) := by
    intro h
    rw [hG h, hV (h + 1)]
    by_cases hh : h < d0
    · have T := transport d0 m hm lam hlam x hdp h hh
      have c1 : ∑ H : Cfg k m, ∑ j : Fin k,
          (if (H j).card = h then (if h < d0 then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h)
            else 0) else 0)
          = ∑ H : Cfg k m, mu d0 m lam H *
            ∑ j ∈ univ.filter (fun j => (H j).card = h), lowS (x H j) (H j) / ((m : ℝ) - h) :=
        Finset.sum_congr rfl fun H _ => by
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hc : (H j).card = h <;> simp [hc, hh, mul_div_assoc]
      have c2 : ∑ H : Cfg k m, ∑ j : Fin k,
          (if (H j).card = h + 1 then mu d0 m lam H * highS (x H j) (H j) else 0)
          = ∑ H : Cfg k m, mu d0 m lam H *
            ∑ j ∈ univ.filter (fun j => (H j).card = h + 1), highS (x H j) (H j) :=
        Finset.sum_congr rfl fun H _ => by
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hc : (H j).card = h + 1 <;> simp [hc]
      rw [c1, c2]
      exact T
    · have h0 : ∑ H : Cfg k m, ∑ j : Fin k,
          (if (H j).card = h then (if h < d0 then mu d0 m lam H * lowS (x H j) (H j) / ((m : ℝ) - h)
            else 0) else 0) = 0 := by
        simp [hh]
      rw [h0]
      exact mul_nonneg (one_div_pos.2 hlam).le (by rw [← hV (h + 1)]; exact hVnn (h + 1))
  have hVm : V (m + 1) = 0 := by
    rw [hV]
    exact Finset.sum_eq_zero fun H _ => Finset.sum_eq_zero fun j _ =>
      if_neg (by have := hcard H j; omega)
  have hshift : ∑ h ∈ range (m + 1), V (h + 1) ≤ ∑ h ∈ range (m + 1), V h := by
    have e1 : ∑ i ∈ range (m + 1), V i = ∑ i ∈ range m, V (i + 1) + V 0 :=
      Finset.sum_range_succ' V m
    have e2 : ∑ i ∈ range (m + 1), V (i + 1) = ∑ i ∈ range m, V (i + 1) + V (m + 1) :=
      Finset.sum_range_succ _ m
    have := hVnn 0
    linarith
  have hVsum : ∑ h ∈ range (m + 1), V h = ∑ H : Cfg k m, ∑ j : Fin k,
      mu d0 m lam H * highS (x H j) (H j) := by
    calc ∑ h ∈ range (m + 1), V h
        = ∑ h ∈ range (m + 1), ∑ H : Cfg k m, ∑ j : Fin k,
            (if (H j).card = h then mu d0 m lam H * highS (x H j) (H j) else 0) :=
          Finset.sum_congr rfl fun h _ => hV h
      _ = ∑ H : Cfg k m, ∑ h ∈ range (m + 1), ∑ j : Fin k,
            (if (H j).card = h then mu d0 m lam H * highS (x H j) (H j) else 0) := Finset.sum_comm
      _ = ∑ H : Cfg k m, ∑ j : Fin k, mu d0 m lam H * highS (x H j) (H j) :=
          Finset.sum_congr rfl fun H _ => by
            have hf := fiber (m + 1) H (fun _ j => mu d0 m lam H * highS (x H j) (H j))
              (fun j => hcard H j)
            exact hf
  rw [hLHSeq]
  calc Aval d0 m * ∑ h ∈ range (m + 1), G h
      = Aval d0 m * ∑ h ∈ range (m + 1), G h := rfl
    _ ≤ Aval d0 m * ∑ h ∈ range (m + 1), (1 / lam) * V (h + 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hGle h) hAval.le
    _ = (Aval d0 m * (1 / lam)) * ∑ h ∈ range (m + 1), V (h + 1) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ α * ∑ h ∈ range (m + 1), V h := by
        rw [hinv]; exact mul_le_mul_of_nonneg_left hshift hα.le
    _ = α * ∑ H : Cfg k m, mu d0 m lam H * ∑ j, highS (x H j) (H j) := by
        rw [hVsum]
        congr 1
        exact Finset.sum_congr rfl fun H _ => by rw [Finset.mul_sum]

end Withholding.Skel
