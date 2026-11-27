import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L89_leoS_act

/-!
# Lemma L90: `symAvg_wpadm`

Group: wp. Difficulty guess: medium. Uses: `leoS_act` (L89_leoS_act).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Lemma B.1, first step (paper l. 1518–1520): averaging over `resPerm` preserves nonnegativity, coverage, the factor and withholding-proofness.

**Proof hint.** As `FiniteObstruction.avg_admissible`: each condition is linear in `y`. For each `g`, apply the condition of `y` at `actP g b` (in the domain), coalition `S.map g` and withdrawals `actP g δ`; `Σ_{o∈S} y (actP g b) (g o) = Σ_{o ∈ S.map g} y (actP g b) o` (`Finset.sum_map`), `actP g (b - δ) = actP g b - actP g δ`, and the worths agree by `leoS_act`. Average (`Finset.sum_le_sum`, `inv_mul`, card `> 0`). -/
theorem symAvg_wpadm {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ)
    (hy : WPAdm y κ) : WPAdm (symAvg y) κ := by
  have hcard : (0 : ℝ) < (Fintype.card (resPerm n n0) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcL : ∀ X : ℝ, ((Fintype.card (resPerm n n0) : ℝ))⁻¹ * ∑ _g : resPerm n n0, X = X := by
    intro X
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne',
      one_mul]
  have hsum : ∀ (b : WOwner n n0 → ℝ) (S : Finset (WOwner n n0)),
      ∑ o ∈ S, symAvg y b o = ((Fintype.card (resPerm n n0) : ℝ))⁻¹ *
        ∑ g : resPerm n n0, ∑ o ∈ S,
          y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm (WOwner n n0)) o) := by
    intro b S
    simp only [symAvg]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hU : ∀ (g : resPerm n n0) (b : WOwner n n0 → ℝ), InUnit b →
      InUnit (actP (g : Equiv.Perm (WOwner n n0)) b) :=
    fun g b hb o => hb _
  have hcpos : (0 : ℝ) ≤ ((Fintype.card (resPerm n n0) : ℝ))⁻¹ := inv_nonneg.mpr hcard.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb o
    simp only [symAvg]
    exact mul_nonneg hcpos (Finset.sum_nonneg fun g _ => hy.nonneg _ (hU g b hb) _)
  · intro b hb S
    rw [hsum]
    have hper : ∀ g : resPerm n n0, leoS b S ≤
        ∑ o ∈ S, y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm (WOwner n n0)) o) := by
      intro g
      have h1 := hy.cover (actP (g : Equiv.Perm (WOwner n n0)) b) (hU g b hb)
        (S.map (g : Equiv.Perm (WOwner n n0)).toEmbedding)
      rw [leoS_act _ g.2 b S, Finset.sum_map] at h1
      exact h1
    calc leoS b S = ((Fintype.card (resPerm n n0) : ℝ))⁻¹ * ∑ _g : resPerm n n0, leoS b S :=
          (hcL _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hper g) hcpos
  · intro b hb
    have hg : ∀ g : resPerm n n0,
        ∑ o ∈ (Finset.univ : Finset (WOwner n n0)),
          y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm (WOwner n n0)) o)
          ≤ κ * leoS b Finset.univ := by
      intro g
      have e : ∑ o : WOwner n n0, y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm (WOwner n n0)) o)
          = ∑ o : WOwner n n0, y (actP (g : Equiv.Perm (WOwner n n0)) b) o :=
        Equiv.sum_comp (g : Equiv.Perm (WOwner n n0)) _
      rw [e]
      have hbud := hy.budget (actP (g : Equiv.Perm (WOwner n n0)) b) (hU g b hb)
      have hL : leoS (actP (g : Equiv.Perm (WOwner n n0)) b) Finset.univ = leoS b Finset.univ := by
        have := leoS_act _ g.2 b Finset.univ
        rwa [Finset.map_univ_equiv] at this
      rw [hL] at hbud
      exact hbud
    calc ∑ o ∈ Finset.univ, symAvg y b o
        = ((Fintype.card (resPerm n n0) : ℝ))⁻¹ * ∑ g : resPerm n n0, ∑ o ∈ Finset.univ,
            y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm (WOwner n n0)) o) :=
          hsum b Finset.univ
      _ ≤ ((Fintype.card (resPerm n n0) : ℝ))⁻¹ * ∑ _g : resPerm n n0, κ * leoS b Finset.univ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hg g) hcpos
      _ = κ * leoS b Finset.univ := hcL _
  · intro b hb S δ hδ hδS
    have hper : ∀ g : resPerm n n0,
        ∑ o ∈ S, y (actP (g : Equiv.Perm (WOwner n n0)) (b - δ)) ((g : Equiv.Perm (WOwner n n0)) o)
          + leoS δ S
        ≤ ∑ o ∈ S, y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm (WOwner n n0)) o) := by
      intro g
      have hbU := hU g b hb
      have hδg : ∀ o, 0 ≤ actP (g : Equiv.Perm (WOwner n n0)) δ o ∧
          actP (g : Equiv.Perm (WOwner n n0)) δ o ≤ actP (g : Equiv.Perm (WOwner n n0)) b o :=
        fun o => hδ _
      have hδS' : ∀ o, o ∉ S.map (g : Equiv.Perm (WOwner n n0)).toEmbedding →
          actP (g : Equiv.Perm (WOwner n n0)) δ o = 0 := by
        intro o ho
        show δ ((g : Equiv.Perm (WOwner n n0))⁻¹ o) = 0
        apply hδS
        intro hmem
        apply ho
        exact Finset.mem_map.mpr ⟨(g : Equiv.Perm (WOwner n n0))⁻¹ o, hmem, by simp⟩
      have h1 := hy.wp (actP (g : Equiv.Perm (WOwner n n0)) b) hbU
        (S.map (g : Equiv.Perm (WOwner n n0)).toEmbedding)
        (actP (g : Equiv.Perm (WOwner n n0)) δ) hδg hδS'
      have hsub : actP (g : Equiv.Perm (WOwner n n0)) b - actP (g : Equiv.Perm (WOwner n n0)) δ
          = actP (g : Equiv.Perm (WOwner n n0)) (b - δ) := by
        funext o
        rfl
      rw [leoS_act _ g.2 δ S, Finset.sum_map, Finset.sum_map, hsub] at h1
      exact h1
    rw [hsum (b - δ) S, hsum b S]
    have hall : ∑ g : resPerm n n0,
        (∑ o ∈ S, y (actP (g : Equiv.Perm (WOwner n n0)) (b - δ)) ((g : Equiv.Perm (WOwner n n0)) o)
          + leoS δ S)
        ≤ ∑ g : resPerm n n0, ∑ o ∈ S,
          y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm (WOwner n n0)) o) :=
      Finset.sum_le_sum fun g _ => hper g
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hall
    have h2 := mul_le_mul_of_nonneg_left hall hcpos
    rw [mul_add] at h2
    have e : ((Fintype.card (resPerm n n0) : ℝ))⁻¹ * ((Fintype.card (resPerm n n0) : ℝ) * leoS δ S)
        = leoS δ S := by
      rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
    linarith

end Withholding.Skel
