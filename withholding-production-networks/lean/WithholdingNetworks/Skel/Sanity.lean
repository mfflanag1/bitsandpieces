import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.DefsWP

/-!
# Sanity checks for the definitions

* The hypotheses of the main statements are satisfiable: an ordered family of forms, a
  technology in `𝔉_d`, an admissible rule with a finite factor on every Leontief
  institution of Lemma 4.7 (pay everybody `T`, factor `km`), and, for each fixed `n0`, a rule
  that is withholding-proof for every coalition (pay everybody `T`, factor `(n+2) n0`).
  (`WPAdm` with one `κ` for *all* `n0`, the hypothesis of Theorem 3.1's lower bound, is
  satisfiable only for `κ ≥ 1 + c(d-1)`; that is Proposition 3.4, not formalised.)
* The Table 2 certificate check is not vacuous: it rejects the paper's rounded value `1.32`
  for the `K = 10^3` row (the certificate gives `1.3152`; the paper's 600-digit value is
  `1.3155`), and accepts `1.3152`.
* Small evaluations of `headN`, `cvec`, and of the network's incidence maps.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-! ## Satisfiability -/

/-- One form on `ℝ^1`. -/
def sanityForms : Forms 1 := ⟨1, fun _ _ => 1, one_pos, fun _ _ => zero_le_one⟩

example : sanityForms.K = 1 := rfl

/-- A linear technology is in `𝔉_1`. -/
theorem sanity_isFd : IsFd (fun x : Fin 1 → ℝ => x 0) where
  nonneg := fun x hx => hx 0
  mono := fun x y _ hxy => hxy 0
  concave := ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => by simp [smul_eq_mul]⟩
  homog := fun c _ x _ => by simp [smul_eq_mul]

section Leo

variable {k m : ℕ} [NeZero k]

lemma s_leo_le_univ {b : Fin k × Fin m → ℝ} (hb : ∀ o, 0 ≤ b o) (S : Finset (Fin k × Fin m)) :
    leoS b S ≤ leoS b univ := by
  unfold leoS
  apply Finset.le_inf'
  intro j _
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ j)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.subset_univ S)) (fun o _ _ => hb o)

lemma s_leo_nonneg {b : Fin k × Fin m → ℝ} (hb : ∀ o, 0 ≤ b o) (S : Finset (Fin k × Fin m)) :
    0 ≤ leoS b S := by
  unfold leoS
  exact Finset.le_inf' _ _ (fun j _ => Finset.sum_nonneg (fun o _ => hb o))

lemma s_leo_empty (b : Fin k × Fin m → ℝ) : leoS b ∅ = 0 := by
  unfold leoS
  apply le_antisymm
  · exact le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (by simp)
  · exact Finset.le_inf' _ _ (fun j _ => by simp)

lemma s_leo_mono {b b' : Fin k × Fin m → ℝ} (h : ∀ o, b' o ≤ b o) :
    leoS b' univ ≤ leoS b univ := by
  unfold leoS
  apply Finset.le_inf'
  intro j _
  exact le_trans (Finset.inf'_le _ (Finset.mem_univ j)) (Finset.sum_le_sum fun o _ => h o)

lemma s_leo_superadd (b δ : Fin k × Fin m → ℝ) :
    leoS (b - δ) univ + leoS δ univ ≤ leoS b univ := by
  unfold leoS
  apply Finset.le_inf'
  intro j _
  have h1 := Finset.inf'_le (fun j => ∑ o ∈ univ.filter (fun o => o.1 = j), (b - δ) o)
    (Finset.mem_univ j)
  have h2 := Finset.inf'_le (fun j => ∑ o ∈ univ.filter (fun o => o.1 = j), δ o)
    (Finset.mem_univ j)
  have h3 : ∑ o ∈ univ.filter (fun o => o.1 = j), (b - δ) o +
      ∑ o ∈ univ.filter (fun o => o.1 = j), δ o = ∑ o ∈ univ.filter (fun o => o.1 = j), b o := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by simp
  linarith

/-- The hypotheses of Lemma 4.7 are satisfiable: paying every owner `T` is admissible with
factor `km`. -/
theorem sanity_leo_rule :
    AdmissibleS (leoS (k := k) (m := m)) (fun b _ => leoS b univ) ∧
      FactorS (leoS (k := k) (m := m)) (fun b _ => leoS b univ) ((k : ℝ) * m) := by
  refine ⟨⟨fun b hb _ => s_leo_nonneg hb univ, fun b hb S => ?_, fun b hb o a ha hab => ?_⟩,
    fun b hb => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [s_leo_empty]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have h2 := s_leo_le_univ hb S
      have h3 := s_leo_nonneg hb univ
      nlinarith
  · apply s_leo_mono
    intro o'
    by_cases h : o' = o
    · subst h; simp [hab]
    · simp [Function.update_of_ne h]
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]

end Leo

/-- For each fixed `n0`, paying every owner `T` is nonnegative, covering and withholding-proof
for every coalition, with factor `(n+2) n0`. -/
theorem sanity_wp_rule (n n0 : ℕ) :
    WPAdm (n := n) (n0 := n0) (fun b _ => leoS b univ) (((n : ℝ) + 2) * n0) := by
  have nn : ∀ b : WOwner n n0 → ℝ, InUnit b → ∀ o, 0 ≤ b o := fun b hb o => (hb o).1
  refine ⟨fun b hb _ => s_leo_nonneg (nn b hb) univ, fun b hb S => ?_, fun b hb => ?_,
    fun b hb S δ hδ hS => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [s_leo_empty]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have h2 := s_leo_le_univ (nn b hb) S
      have h3 := s_leo_nonneg (nn b hb) univ
      nlinarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp [s_leo_empty]
    · simp only [Finset.sum_const, nsmul_eq_mul]
      have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hSne.card_pos
      have hδ0 : ∀ o, 0 ≤ δ o := fun o => (hδ o).1
      have h2 := s_leo_le_univ hδ0 S
      have h3 := s_leo_superadd b δ
      have h4 : 0 ≤ leoS (b - δ) univ :=
        s_leo_nonneg (fun o => by simp only [Pi.sub_apply]; linarith [(hδ o).2]) univ
      have h5 := s_leo_nonneg hδ0 univ
      nlinarith

/-! ## The Table 2 certificate check is not vacuous -/

/-- The `K = 10^3` row with the paper's rounded value `1.32` is rejected... -/
example : certOK 2 2 580 4 30 13200 10000 = false := by decide +kernel

/-- ...and accepted at `1.3152`. -/
example : certOK 2 2 580 4 30 13152 10000 = true := by decide +kernel

/-- `Z · 2! = 2 (1 + 16 + 128)` at `d0 = 2`, `λ = 16` (`Z = 145`, so `k = ⌈4 Z⌉ = 580`). -/
example : headN 2 16 3 = 290 := by decide

example : cvec (n := 1) 5 3 7 0 = 5 ∧ cvec (n := 1) 5 3 7 1 = 3 ∧ cvec (n := 1) 5 3 7 2 = 7 := by
  decide

/-! ## The network -/

example : dtl (((0 : Fin 2), ME.uv (1 : Fin 3)) : DE 2 3 2) = Sum.inr (0, MV.u 1) := rfl
example : dhd (((1 : Fin 2), ME.rs (0 : Fin 2)) : DE 2 3 2) = Sum.inl 2 := rfl
example : dtl (((1 : Fin 2), ME.sl (0 : Fin 2)) : DE 2 3 2) = Sum.inl 1 := rfl
example : (dsnk : DV 2 3 2) = Sum.inl 2 := rfl
example : Fintype.card (DE 2 3 2) = 2 * (2 + 2 * 3 + 3 + 3 * 2 + 2) := by decide

end Withholding.Skel
