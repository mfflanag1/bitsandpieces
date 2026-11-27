import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L69_F2_core
import ExactGamesLeximin.ExactGames.Skel.L75_F2_H_val
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L81: `F2_cut`

Group: fam2. Uses: `F2_core` (L69_F2_core), `F2_H_val` (L75_F2_H_val), `envOf_bounds` (L04_envOf_bounds), `envOf_spec` (L01_envOf_spec), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 902–905): `(P, H)` is a cut of `φ`, `v(H) = 2D(h-1) < 2Dh = φ(H)`.

**Proof hint.** `IsCut`: `cf H = (cf P)ᶜ` (`cf_set_facts`, `range (m+h) \ range m = Ico m (m+h)`), `D < 2D`. `v(cf H)`: `≥` by `envOf_bounds` + `F2_H_val`, `≤` by `envOf_spec` at `.inl 1` (`z`). `xs ψ (cf H) = h · 2D` (`cf_facts`). `D > 0` (`ρ ≥ 2`). -/
theorem F2_cut (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    IsCut (F2.psi m h) (cf (m + h) (F2.P m)) (cf (m + h) (F2.H m h)) ∧
      F2.game m h (cf (m + h) (F2.H m h)) = 2 * F2.D h * ((h : ℝ) - 1) ∧
      xs (F2.psi m h) (cf (m + h) (F2.H m h)) = 2 * F2.D h * h ∧ 0 < F2.D h := by
  have hh' : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hD : 0 < F2.D h := by unfold F2.D F2.rho; nlinarith
  have hpsiD : ∀ i : Fin (m + h), i.val < m → F2.psi m h i = F2.D h := by
    intro i hi
    have hP : i.val ∈ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
    have hH : i.val ∉ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; omega
    simp [F2.psi, F2.phi, hP, hH]
  have hpsi2 : ∀ i : Fin (m + h), m ≤ i.val → F2.psi m h i = 2 * F2.D h := by
    intro i hi
    have hnP : i.val ∉ F2.P m := by simp only [F2.P, Finset.mem_range]; omega
    have hH : i.val ∈ F2.H m h := by simp only [F2.H, Finset.mem_Ico]; exact ⟨hi, i.isLt⟩
    simp [F2.psi, F2.phi, hnP, hH]
  have hHlt : ∀ k ∈ F2.H m h, k < m + h := by
    intro k hk; simp only [F2.H, Finset.mem_Ico] at hk; omega
  have hcore := F2_core m h hm hh
  have hτ : ∀ j, xs (F2.G m h j) univ = F2.game m h univ := fun j => (hcore.1 j).1
  have hEB := envOf_bounds (F2.G m h) hτ
  have hGcf : ∀ j (T : Finset ℕ), (∀ k ∈ T, k < m + h) →
      xs (F2.G m h j) (cf (m + h) T) = ∑ k ∈ T, F2.gen m h j k :=
    fun j T hT => (cf_facts T hT).1 (fun k => F2.gen m h j k)
  have hval : F2.game m h (cf (m + h) (F2.H m h)) = 2 * F2.D h * ((h : ℝ) - 1) := by
    apply le_antisymm
    · have hup := (envOf_spec (F2.G m h) (cf (m + h) (F2.H m h))).1 (Sum.inl 1)
      rw [hGcf _ _ hHlt] at hup
      have hz : ∑ k ∈ F2.H m h, F2.gen m h (Sum.inl 1) k = ∑ k ∈ F2.H m h, F2.z m h k := rfl
      rw [hz, (F2_H_val m h hm hh).2] at hup
      exact hup
    · exact ((hEB (cf (m + h) (F2.H m h)) (2 * F2.D h * ((h : ℝ) - 1))).1 (fun j => by
        rw [hGcf j _ hHlt]
        exact (F2_H_val m h hm hh).1 j)).1
  have hsum : xs (F2.psi m h) (cf (m + h) (F2.H m h)) = 2 * F2.D h * h := by
    have h1 : xs (F2.psi m h) (cf (m + h) (F2.H m h)) = ∑ k ∈ F2.H m h, F2.phi m h k := by
      rw [← (cf_facts (F2.H m h) hHlt).1 (fun k => F2.phi m h k)]
      rfl
    rw [h1, Finset.sum_congr rfl (fun k hk => by
      have hkm : m ≤ k := by simp only [F2.H, Finset.mem_Ico] at hk; omega
      exact hpsi2 ⟨k, by simp only [F2.H, Finset.mem_Ico] at hk; omega⟩ hkm), Finset.sum_const,
      nsmul_eq_mul]
    simp [F2.H]
    ring
  refine ⟨⟨⟨⟨0, by omega⟩, by simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and,
      F2.P, Finset.mem_range]; omega⟩,
    ⟨⟨m, by omega⟩, by simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and,
      F2.H, Finset.mem_Ico]; omega⟩,
    ?_, ?_⟩, hval, hsum, hD⟩
  · ext i
    have := i.isLt
    simp only [Finset.mem_compl, cf, Finset.mem_filter, Finset.mem_univ, true_and, F2.P,
      F2.H, Finset.mem_range, Finset.mem_Ico]
    constructor <;> intro hi <;> omega
  · intro i hi j hj
    have hi' : i.val < m := by
      simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, F2.P, Finset.mem_range] at hi
      exact hi
    have hj' : m ≤ j.val := by
      simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, F2.H, Finset.mem_Ico] at hj
      exact hj.1
    rw [hpsiD i hi', hpsi2 j hj']
    nlinarith

end ExactGames.Skel
