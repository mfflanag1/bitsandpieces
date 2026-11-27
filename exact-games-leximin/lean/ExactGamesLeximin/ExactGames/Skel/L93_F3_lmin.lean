import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L87_F3_core
import ExactGamesLeximin.ExactGames.Skel.L90_F3_stage1
import ExactGamesLeximin.ExactGames.Skel.L91_F3_stage2
import ExactGamesLeximin.ExactGames.Skel.L92_F3_stage3

/-!
# Lemma L93: `F3_lmin`

Group: fam3. Uses: `F3_core` (L87_F3_core), `F3_stage1` (L90_F3_stage1), `F3_stage2` (L91_F3_stage2), `F3_stage3` (L92_F3_stage3).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 6.3**: `Lmin(v) = 1_{{p₁,p₂}∪Q} + 2e_{p₃} + 3·1_H` (Lemma 3.3 with levels `1 < 2 < 3`, l. 980–988).

**Proof hint.** `F3.psi m h = F3.G m h (.inl 3)`. `staged`, `stagedHyp_of_levels [1, 2, 3]`; `ψ i = 1` iff `i.val < 2 ∨ i.val ∈ Q`, `= 2` iff `i.val = 2`, `= 3` iff `m ≤ i.val` (`simp [F3.psi, F3.phi, F3.Q, F3.H]`, `omega`). Use `F3_stage1/2/3`. -/
theorem F3_lmin (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) : IsLmin (F3.game m h) (F3.psi m h) := by
  have hcore : F3.psi m h ∈ Core (F3.game m h) := by
    have hpsi : F3.psi m h = F3.G m h (Sum.inl 3) := by funext i; rfl
    rw [hpsi]; exact (F3_core m h hm hh).1 (Sum.inl 3)
  have hD : ∀ i : Fin (m + h), F3.psi m h i = 1 ∨ F3.psi m h i = 2 ∨ F3.psi m h i = 3 := by
    intro i
    have := i.isLt
    unfold F3.psi F3.phi
    simp only [F3.Q, F3.H, Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hA : ∀ i : Fin (m + h), (i.val < 2 ∨ i.val ∈ F3.Q m) → F3.psi m h i = 1 := by
    intro i hi
    have := i.isLt
    unfold F3.psi F3.phi
    simp only [F3.Q, F3.H, Finset.mem_Ico] at hi ⊢
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hB : ∀ i : Fin (m + h), i.val = 2 → F3.psi m h i = 2 := by
    intro i hi
    have := i.isLt
    unfold F3.psi F3.phi
    simp only [F3.Q, F3.H, Finset.mem_Ico] at hi ⊢
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hC : ∀ i : Fin (m + h), m ≤ i.val → F3.psi m h i = 3 := by
    intro i hi
    have := i.isLt
    unfold F3.psi F3.phi
    simp only [F3.Q, F3.H, Finset.mem_Ico] at hi ⊢
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  -- the value of ψ determines the block of i
  have hval1 : ∀ i : Fin (m + h), F3.psi m h i = 1 → (i.val < 2 ∨ i.val ∈ F3.Q m) := by
    intro i hi
    by_contra hc
    have := i.isLt
    simp only [F3.Q, Finset.mem_Ico] at hc
    rcases (show i.val = 2 ∨ m ≤ i.val by omega) with h2 | h2
    · rw [hB i h2] at hi; norm_num at hi
    · rw [hC i h2] at hi; norm_num at hi
  have hval2 : ∀ i : Fin (m + h), F3.psi m h i = 2 → i.val = 2 := by
    intro i hi
    by_contra hc
    have := i.isLt
    rcases (show (i.val < 2 ∨ i.val ∈ F3.Q m) ∨ m ≤ i.val by
      simp only [F3.Q, Finset.mem_Ico]; omega) with h1 | h1
    · rw [hA i h1] at hi; norm_num at hi
    · rw [hC i h1] at hi; norm_num at hi
  have hval3 : ∀ i : Fin (m + h), F3.psi m h i = 3 → m ≤ i.val := by
    intro i hi
    by_contra hc
    have := i.isLt
    rcases (show (i.val < 2 ∨ (3 ≤ i.val ∧ i.val < m)) ∨ i.val = 2 by omega) with h1 | h1
    · rw [hA i (by simpa [F3.Q, Finset.mem_Ico] using h1)] at hi; norm_num at hi
    · rw [hB i h1] at hi; norm_num at hi
  refine staged hcore (stagedHyp_of_levels [1, 2, 3] ?_ ?_)
  · intro μ hμ x hx hlow hup
    have hμ' : μ = 1 ∨ μ = 2 ∨ μ = 3 := by
      rcases List.mem_cons.mp hμ with h0 | h0
      · exact Or.inl h0
      rcases List.mem_cons.mp h0 with h0 | h0
      · exact Or.inr (Or.inl h0)
      exact Or.inr (Or.inr (List.mem_singleton.mp h0))
    rcases hμ' with rfl | rfl | rfl
    · have hx1 : ∀ i, (i.val < 2 ∨ i.val ∈ F3.Q m) → x i = 1 :=
        F3_stage1 m h hm hh x hx (fun i => hup i (by rcases hD i with h1 | h1 | h1 <;> rw [h1] <;> norm_num))
      intro i hi
      exact hx1 i (hval1 i hi)
    · have hx1 : ∀ i, (i.val < 2 ∨ i.val ∈ F3.Q m) → x i = 1 := fun i hi =>
        (hlow i (by rw [hA i hi]; norm_num)).trans (hA i hi)
      have hx2 := F3_stage2 m h hm hh x hx hx1 (fun i hi => hup i (by
        rcases hi with h1 | h1
        · rw [hB i h1]
        · rw [hC i h1]; norm_num))
      intro i hi
      exact hx2 i (hval2 i hi)
    · have hlowψ : ∀ i : Fin (m + h), i.val < m → x i = F3.psi m h i := by
        intro i _
        have hlt : F3.psi m h i < 3 := by
          rcases hD i with h1 | h1 | h1
          · rw [h1]; norm_num
          · rw [h1]; norm_num
          · exact absurd (hval3 i h1) (by omega)
        exact hlow i hlt
      have hupψ : ∀ i : Fin (m + h), m ≤ i.val → 3 ≤ x i := fun i hi =>
        hup i (by simp [hC i hi])
      intro i hi
      exact F3_stage3 m h hm hh x hx hlowψ hupψ i (hval3 i hi)
  · intro i
    rcases hD i with h1 | h1 | h1 <;> simp [h1]

end ExactGames.Skel
