import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L69_F2_core
import ExactGamesLeximin.ExactGames.Skel.L78_F2_stage1
import ExactGamesLeximin.ExactGames.Skel.L79_F2_stage2

/-!
# Lemma L80: `F2_lmin`

Group: fam2. Uses: `F2_core` (L69_F2_core), `F2_stage1` (L78_F2_stage1), `F2_stage2` (L79_F2_stage2).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 6.2**: `Lmin(v) = D 1_P + 2D 1_H` (Lemma 3.3 with levels `D < 2D`, l. 943).

**Proof hint.** `F2.psi m h = F2.G m h (.inl 2)` (`funext; rfl`) is in the core. `staged`, `stagedHyp_of_levels [D, 2D]`: `ψ i = D` iff `i.val < m`, `= 2D` iff `m ≤ i.val` (`D > 0`). Level `D`: `hup` gives `x ≥ D` everywhere, `F2_stage1`. Level `2D`: `hlow` gives `x = D` on `P`, `hup` gives `x ≥ 2D` on `H`; `F2_stage2`. -/
theorem F2_lmin (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) : IsLmin (F2.game m h) (F2.psi m h) := by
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
  have hpsi_range : ∀ i : Fin (m + h), F2.psi m h i = F2.D h ∨ F2.psi m h i = 2 * F2.D h := by
    intro i
    by_cases hi : i.val < m
    · left; exact hpsiD i hi
    · right; exact hpsi2 i (by omega)
  have hψmem : F2.psi m h ∈ Core (F2.game m h) := (F2_core m h hm hh).1 (Sum.inl 2)
  refine staged hψmem ?_
  unfold StagedHyp
  intro μ hμ x hx hlow hhigh i hiμ
  have hμ' : μ = F2.D h ∨ μ = 2 * F2.D h := by
    obtain ⟨j, rfl⟩ := hμ
    exact hpsi_range j
  rcases hμ' with rfl | rfl
  · have hge : ∀ i', F2.D h ≤ x i' := fun i' => hhigh i' (by
      rcases hpsi_range i' with h1 | h1 <;> rw [h1] <;> linarith)
    have hi : i.val < m := by
      by_contra hc
      rw [hpsi2 i (by omega)] at hiμ
      linarith
    exact F2_stage1 m h hm hh x hx hge i hi
  · have h2a : ∀ i' : Fin (m + h), i'.val < m → x i' = F2.D h := fun i' hi' => by
      rw [hlow i' (by rw [hpsiD i' hi']; linarith), hpsiD i' hi']
    have h2b : ∀ i' : Fin (m + h), m ≤ i'.val → 2 * F2.D h ≤ x i' := fun i' hi' =>
      hhigh i' (le_of_eq (hpsi2 i' hi').symm)
    have hi : m ≤ i.val := by
      by_contra hc
      rw [hpsiD i (by omega)] at hiμ
      linarith
    exact F2_stage2 m h hm hh x hx h2a h2b i hi

end ExactGames.Skel
