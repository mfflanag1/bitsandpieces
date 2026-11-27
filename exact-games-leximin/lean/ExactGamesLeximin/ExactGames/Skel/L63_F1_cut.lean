import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L59_F1_core
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L63: `F1_cut`

Group: fam1. Uses: `F1_core` (L59_F1_core), `envOf_spec` (L01_envOf_spec), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.1 (l. 863–865, 882–883): `({1..m}, {r})` is a cut of `φ`, and it is slack (`v({r}) = 0 < m - 2`).

**Proof hint.** `IsCut`: `cf (m+1) {m} = (cf (m+1) (range m))ᶜ` (`cf_set_facts`; `range (m+1) \ range m = {m}`); levels `1 < m - 2`. Slack: `v (cf (m+1) {m}) = 0` (zero-normalized, `cf {m} = {⟨m, _⟩}`) and `xs (F1.psi m) (cf (m+1) {m}) = m - 2 > 0`. -/
theorem F1_cut (m : ℕ) (hm : 4 ≤ m) :
    IsCut (F1.psi m) (cf (m + 1) (range m)) (cf (m + 1) {m}) ∧
      F1.game m (cf (m + 1) {m}) < xs (F1.psi m) (cf (m + 1) {m}) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hcfm : cf (m + 1) {m} = {(⟨m, by omega⟩ : Fin (m + 1))} := by
    ext i
    simp [cf, Fin.ext_iff]
  have hcut : IsCut (F1.psi m) (cf (m + 1) (range m)) (cf (m + 1) {m}) := by
    refine ⟨⟨⟨0, by omega⟩, ?_⟩, ⟨⟨m, by omega⟩, ?_⟩, ?_, ?_⟩
    · simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      omega
    · simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    · ext i
      simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_range, Finset.mem_singleton]
      have := i.isLt
      constructor <;> intro h <;> omega
    · intro i hi j hj
      simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_singleton] at hi hj
      have hjn : ¬ j.val < m := by omega
      have hin : ¬ i.val = m := by omega
      show (if i.val < m then (1 : ℝ) else 0) + (if i.val = m then (m : ℝ) - 2 else 0) <
        (if j.val < m then (1 : ℝ) else 0) + (if j.val = m then (m : ℝ) - 2 else 0)
      rw [if_pos hi, if_neg hin, if_neg hjn, if_pos hj]
      linarith
  have h0 : xs (F1.G m 1) {(⟨m, by omega⟩ : Fin (m + 1))} = 0 := by
    simp only [xs, Finset.sum_singleton]
    show F1.gen m 1 m = 0
    have h2 : m ≠ 2 := by omega
    have h3 : m ≠ 3 := by omega
    simp [F1.gen, F1.g2, h2, h3]
  have hpsi : xs (F1.psi m) {(⟨m, by omega⟩ : Fin (m + 1))} = (m : ℝ) - 2 := by
    simp only [xs, Finset.sum_singleton]
    show F1.phi m m = (m : ℝ) - 2
    simp [F1.phi]
  refine ⟨hcut, ?_⟩
  have hle : F1.game m (cf (m + 1) {m}) ≤ xs (F1.G m 1) (cf (m + 1) {m}) :=
    Finset.inf'_le (fun j => xs (F1.G m j) (cf (m + 1) {m})) (Finset.mem_univ 1)
  rw [hcfm] at hle ⊢
  rw [hpsi]
  rw [h0] at hle
  linarith

end ExactGames.Skel
