import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L69_F2_core
import ExactGamesLeximin.ExactGames.Skel.L67_F2_total_wpq
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts
import ExactGamesLeximin.ExactGames.Skel.L07_sum_pin

/-!
# Lemma L79: `F2_stage2`

Group: fam2. Uses: `F2_core` (L69_F2_core), `F2_total_wpq` (L67_F2_total_wpq), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts), `sum_pin` (L07_sum_pin).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2, Leximin (l. 942–943), stage 2: if `x = D` on `P` and `x ≥ 2D` on `H`, then `x(H) = 2Dh` forces `x = 2D` on `H`.

**Proof hint.** `xs x univ = D(m+2h)` (core, `ψ = G (.inl 2)` total); `xs x (cf P) = mD` (`cf_facts`), so `xs x (cf H) = 2Dh = ∑_{cf H} 2D`; `sum_pin` on `cf H` (complement of `cf P`). -/
theorem F2_stage2 (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    ∀ x ∈ Core (F2.game m h), (∀ i : Fin (m + h), i.val < m → x i = F2.D h) →
      (∀ i : Fin (m + h), m ≤ i.val → 2 * F2.D h ≤ x i) →
      ∀ i : Fin (m + h), m ≤ i.val → x i = 2 * F2.D h := by
  intro x hx hP hH i hi
  have hcore := F2_core m h hm hh
  have hG : ∀ j, xs (F2.G m h j) univ = F2.game m h univ := fun j => (hcore.1 j).1
  have hphiTot : xs (F2.G m h (Sum.inl 2)) univ = F2.D h * (m + 2 * h) := by
    rw [← (F2_total_wpq m h hm hh).2.1]
    exact Fin.sum_univ_eq_sum_range (fun k => F2.phi m h k) (m + h)
  have htau : F2.game m h univ = F2.D h * (m + 2 * h) := by
    rw [← hG (Sum.inl 2)]; exact hphiTot
  have hxU : xs x univ = F2.D h * (m + 2 * h) := hx.1.trans htau
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : Fin (m + h), g i.val = x i :=
    ⟨fun k => if hk : k < m + h then x ⟨k, hk⟩ else 0, fun i => by simp⟩
  have hcf : ∀ T : Finset ℕ, (∀ k ∈ T, k < m + h) → xs x (cf (m + h) T) = ∑ k ∈ T, g k := by
    intro T hT
    rw [← (cf_facts T hT).1 g]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  have hU : xs x univ = ∑ k ∈ range (m + h), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (m + h)]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  have hHlt : ∀ k ∈ F2.H m h, k < m + h := by
    intro k hk; simp only [F2.H, Finset.mem_Ico] at hk; omega
  have hsplitP : ∑ k ∈ range (m + h), g k = ∑ k ∈ F2.P m, g k + ∑ k ∈ F2.H m h, g k := by
    simp only [F2.P, F2.H, Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_consecutive g (Nat.zero_le m) (show m ≤ m + h by omega)]
  have hPg : ∀ k (hk : k < m), g k = F2.D h := fun k hk =>
    (hg ⟨k, by omega⟩).trans (hP ⟨k, by omega⟩ hk)
  have hPsum : ∑ k ∈ F2.P m, g k = (m : ℝ) * F2.D h := by
    rw [Finset.sum_congr rfl (fun k hk => hPg k (by simpa [F2.P] using hk)), Finset.sum_const,
      nsmul_eq_mul]
    simp [F2.P]
  have eq1 : ∑ k ∈ range (m + h), g k = F2.D h * (m + 2 * h) := hU.symm.trans hxU
  have hHsum : ∑ k ∈ F2.H m h, g k = 2 * (h : ℝ) * F2.D h := by
    linear_combination eq1 - hsplitP - hPsum
  have hcardH : ((cf (m + h) (F2.H m h)).card : ℝ) = (h : ℝ) := by
    rw [(cf_facts (F2.H m h) hHlt).2]
    simp [F2.H]
  have hle : ∑ i ∈ cf (m + h) (F2.H m h), x i ≤ ∑ i ∈ cf (m + h) (F2.H m h), 2 * F2.D h := by
    have hl : ∑ i ∈ cf (m + h) (F2.H m h), x i = 2 * (h : ℝ) * F2.D h := by
      rw [← hHsum, ← hcf _ hHlt]
    rw [hl, Finset.sum_const, nsmul_eq_mul, hcardH]
    exact le_of_eq (by ring)
  have hge : ∀ i' ∈ cf (m + h) (F2.H m h), (fun _ => 2 * F2.D h) i' ≤ x i' := fun i' hi' =>
    hH i' (by simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, F2.H, Finset.mem_Ico] at hi'; exact hi'.1)
  have hpin := sum_pin x (fun _ => 2 * F2.D h) (cf (m + h) (F2.H m h)) hge hle
  exact hpin i (by simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, F2.H, Finset.mem_Ico]; exact ⟨hi, i.isLt⟩)

end ExactGames.Skel
