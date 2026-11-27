import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L27_protector
import ExactGamesLeximin.ExactGames.Skel.L25_h1_setup
import ExactGamesLeximin.ExactGames.Skel.L26_h1_witness

/-!
# Lemma L28: `h1_small`

Group: sec5. Uses: `protector` (L27_protector), `h1_setup` (L25_h1_setup), `h1_witness` (L26_h1_witness).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 5.2 (l. 747–751), `m = 1` and `m = 2`.

**Proof hint.** `m = 1`: `L = {i}`, `L.erase i = ∅` has no nonempty subset (`protector`). `m = 2`: `L = {a, b}` (`Finset.card_eq_two`); `protector` forces `Q_a = {b}`, `Q_b = {a}`. With `z` from `h1_witness`: `z b ≥ φ r + φ b`, `z a ≥ φ r + φ a` (tightness, `z r = 0`), and `z a + z b = φ r + φ a + φ b`, so `φ r ≤ 0`, contradicting `h1_setup`. (Or apply `sacrifice_budget` with weights `1, 1`.) -/
theorem h1_small {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : IsLmin v φ) {L : Finset (Fin n)} {r : Fin n}
    (hcut : IsCut φ L {r}) : L.card ≠ 1 ∧ L.card ≠ 2 := by
  obtain ⟨hrL, hN, _, hpos, _⟩ := h1_setup hz hφ.1 hcut
  have prot := protector hz hφ hcut
  obtain ⟨z, zC, hzr, hzL, _⟩ := h1_witness hv hz hφ.1 hrL hN
  refine ⟨?_, ?_⟩
  · intro h1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hiL : i ∈ L := by
      rw [hi]
      exact mem_singleton_self i
    obtain ⟨Q, hQ, hQne, _⟩ := prot i hiL
    rw [hi, Finset.erase_singleton, Finset.subset_empty] at hQ
    rw [hQ] at hQne
    exact Finset.not_nonempty_empty hQne
  · intro h2
    obtain ⟨a, b, hab, hLab⟩ := Finset.card_eq_two.mp h2
    have haL : a ∈ L := by
      rw [hLab]
      exact mem_insert_self a {b}
    have hbL : b ∈ L := by
      rw [hLab]
      exact mem_insert_of_mem (mem_singleton_self b)
    have only_b : ∀ x ∈ L.erase a, x = b := by
      intro x hx
      rw [Finset.mem_erase, hLab, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.2 with h | h
      · exact absurd h hx.1
      · exact h
    have only_a : ∀ x ∈ L.erase b, x = a := by
      intro x hx
      rw [Finset.mem_erase, hLab, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.2 with h | h
      · exact h
      · exact absurd h hx.1
    obtain ⟨Qa, hQa, hQane, hTa⟩ := prot a haL
    obtain ⟨Qb, hQb, hQbne, hTb⟩ := prot b hbL
    have hQa' : Qa = {b} := by
      obtain ⟨q, hq⟩ := hQane
      have hqb : q = b := only_b q (hQa hq)
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨by rw [← hqb]; exact hq, fun x hx => ?_⟩
      exact only_b x (hQa hx)
    have hQb' : Qb = {a} := by
      obtain ⟨q, hq⟩ := hQbne
      have hqa : q = a := only_a q (hQb hq)
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨by rw [← hqa]; exact hq, fun x hx => ?_⟩
      exact only_a x (hQb hx)
    rw [hQa'] at hTa
    rw [hQb'] at hTb
    have hrb : r ≠ b := fun h => hrL (by rw [h]; exact hbL)
    have hra : r ≠ a := fun h => hrL (by rw [h]; exact haL)
    have hzb : φ r + φ b ≤ z b := by
      have h1 : xs φ {r, b} = v {r, b} := hTa
      have h2 : v {r, b} ≤ xs z {r, b} := zC.2 {r, b}
      have h3 : xs z {r, b} = z r + z b := by
        unfold xs
        exact Finset.sum_pair hrb
      have h4 : xs φ {r, b} = φ r + φ b := by
        unfold xs
        exact Finset.sum_pair hrb
      linarith
    have hza : φ r + φ a ≤ z a := by
      have h1 : xs φ {r, a} = v {r, a} := hTb
      have h2 : v {r, a} ≤ xs z {r, a} := zC.2 {r, a}
      have h3 : xs z {r, a} = z r + z a := by
        unfold xs
        exact Finset.sum_pair hra
      have h4 : xs φ {r, a} = φ r + φ a := by
        unfold xs
        exact Finset.sum_pair hra
      linarith
    have hL1 : xs z L = z a + z b := by
      rw [hLab]
      unfold xs
      exact Finset.sum_pair hab
    have hL2 : xs φ L = φ a + φ b := by
      rw [hLab]
      unfold xs
      exact Finset.sum_pair hab
    linarith

end ExactGames.Skel
