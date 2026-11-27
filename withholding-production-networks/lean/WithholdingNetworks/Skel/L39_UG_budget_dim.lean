import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd
import WithholdingNetworks.Skel.L35_UG_basic
import WithholdingNetworks.Skel.L32_fd_zero

/-!
# Lemma L39: `UG_budget_dim`

Group: fd. Difficulty guess: medium. Uses: `UG_basic` (L35_UG_basic), `fd_zero` (L32_fd_zero).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Prop. 4.5: `U_N ≤ d T` for every `F ∈ 𝔉_d`.

**Proof hint.** Copy `GrandMarginal.U_budget_dim` (paper l. 1052–1056) with `G` for `F τ`: `ρ_i = Σ_{e:C_e>0} b_ie/C_e`; if `ρ_i ≥ 1`, `U_i ≤ T ≤ ρ_i T`; else `C - b_i ≥ (1-ρ_i)C` so `G(C-b_i) ≥ G((1-ρ_i)•C) = (1-ρ_i)T` (`hG.mono`, `hG.homog` with `1 - ρ_i > 0`); and `Σ_i ρ_i ≤ d`. -/
theorem UG_budget_dim {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin d → ℝ) → ℝ}
    (hG : IsFd G) {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    ∑ i, UG G b i ≤ d * G (agg b) := by
  classical
  set C := agg b with hCdef
  have hC : ∀ e, 0 ≤ C e := fun e => by
    simp only [C, agg, Finset.sum_apply]; exact sum_nonneg fun h _ => hb h e
  have hC0 : (0 : Fin d → ℝ) ≤ C := hC
  have hT : 0 ≤ G C := hG.nonneg C hC0
  set P := univ.filter (fun e : Fin d => 0 < C e)
  set ρ : ι → ℝ := fun i => ∑ e ∈ P, b i e / C e
  have hbC : ∀ i e, b i e ≤ C e := fun i e => by
    have := le_agg hb {i} e; simpa using this
  have hρ : ∀ i e, b i e ≤ ρ i * C e := by
    intro i e
    by_cases he : 0 < C e
    · have hmem : e ∈ P := mem_filter.2 ⟨mem_univ _, he⟩
      have h1 : b i e / C e ≤ ρ i :=
        single_le_sum (f := fun e => b i e / C e)
          (fun e' he' => div_nonneg (hb i e') (hC e')) hmem
      have := (div_le_iff₀ he).1 h1
      linarith
    · have hCe : C e = 0 := le_antisymm (not_lt.1 he) (hC e)
      have : b i e = 0 := le_antisymm (hCe ▸ hbC i e) (hb i e)
      rw [this, hCe, mul_zero]
  have hUi : ∀ i, UG G b i ≤ ρ i * G C := by
    intro i
    have hρ0 : 0 ≤ ρ i := sum_nonneg fun e _ => div_nonneg (hb i e) (hC e)
    unfold UG
    by_cases h1 : 1 ≤ ρ i
    · have := hG.nonneg (C - b i) (agg_sub_nonneg hb i)
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hT]
    · push Not at h1
      have hmono : G ((1 - ρ i) • C) ≤ G (C - b i) :=
        hG.mono _ _ (smul_nonneg (by linarith) hC0)
          (fun e => by simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; nlinarith [hρ i e])
      rw [hG.homog (1 - ρ i) (by linarith) C hC0] at hmono
      linarith
  have hsum : ∑ i, ρ i ≤ d := by
    simp only [ρ]
    rw [sum_comm]
    have : ∀ e ∈ P, ∑ i, b i e / C e = 1 := by
      intro e he
      have hpos := (mem_filter.1 he).2
      rw [← sum_div]
      have : ∑ i, b i e = C e := by simp [C, agg, Finset.sum_apply]
      rw [this, div_self hpos.ne']
    rw [sum_congr rfl this]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have := card_le_univ P
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  calc ∑ i, UG G b i ≤ ∑ i, ρ i * G C := sum_le_sum fun i _ => hUi i
    _ = (∑ i, ρ i) * G C := by rw [sum_mul]
    _ ≤ d * G C := mul_le_mul_of_nonneg_right hsum hT

end Withholding.Skel
