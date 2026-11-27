/-
Withholding / destruction-proofness, Proposition "A finite obstruction" (dim:finite-lower).

Leontief technology `F(C) = min_j C_j` on `d = n + 2` resources, `N = (d-1) t + 1` owners,
each with endowment box `[0,1]^d`. Every nonnegative rule that covers every coalition and is
destruction-proof for every coalition has factor at least
  `1 + (t-1)((d-1)t-1) / (2t^2 + (d-3)t - 1)`,
and for `d = 2` at least `1 + (t-1)/(2t)`.

The proof follows the manuscript: average the rule over all relabellings of owners and of
resources (this is proved here, not assumed), then use three profiles P0, P1, P2.
-/
import Mathlib

namespace Withholding.FiniteObstruction

open Finset

/-- Owners. `inl (g, k)` is the `k`-th owner of group `g` (whose resource is `some g`);
`inr ()` is the owner of the last resource `none`. With `m = d - 1` groups there are
`m t + 1` owners. -/
abbrev Owner (m t : ℕ) := (Fin m × Fin t) ⊕ Unit

/-- Resources: `some g` for the `m = d - 1` group resources, `none` for the `d`-th one. -/
abbrev Res (m : ℕ) := Option (Fin m)

/-- A report profile: `b i r` is owner `i`'s report of resource `r`. -/
abbrev Profile (m t : ℕ) := Owner m t → Res m → ℝ

variable {m t : ℕ}

/-- The Leontief technology `F(x) = min_r x_r`. -/
noncomputable def leontief (x : Res m → ℝ) : ℝ := univ.inf' univ_nonempty x

/-- Aggregate report `b_S` of a coalition. -/
def agg (b : Profile m t) (S : Finset (Owner m t)) : Res m → ℝ := fun r => ∑ i ∈ S, b i r

/-- The bounded domain of unit boxes. -/
def InBox (b : Profile m t) : Prop := ∀ i r, 0 ≤ b i r ∧ b i r ≤ 1

/-- A rule `y` is nonnegative, covers every coalition, has factor `κ`, and is
destruction-proof for every coalition, all on the domain of unit boxes. -/
structure Admissible (y : Profile m t → Owner m t → ℝ) (κ : ℝ) : Prop where
  nonneg : ∀ b, InBox b → ∀ i, 0 ≤ y b i
  cover : ∀ b, InBox b → ∀ S : Finset (Owner m t), leontief (agg b S) ≤ ∑ i ∈ S, y b i
  budget : ∀ b, InBox b → ∑ i, y b i ≤ κ * leontief (agg b univ)
  dp : ∀ (b δ : Profile m t) (S : Finset (Owner m t)), InBox b →
        (∀ i r, 0 ≤ δ i r ∧ δ i r ≤ b i r) → (∀ i, i ∉ S → ∀ r, δ i r = 0) →
        ∑ i ∈ S, y (b - δ) i ≤ ∑ i ∈ S, y b i

/-! ## Symmetrisation -/

/-- The relabelling group: permutations of owners and of resources. -/
abbrev Sym (m t : ℕ) := Equiv.Perm (Owner m t) × Equiv.Perm (Res m)

/-- Relabel a profile. -/
def act (g : Sym m t) (b : Profile m t) : Profile m t := fun i r => b (g.1.symm i) (g.2.symm r)

/-- The averaged rule. -/
noncomputable def avg (y : Profile m t → Owner m t → ℝ) : Profile m t → Owner m t → ℝ :=
  fun b i => (Fintype.card (Sym m t) : ℝ)⁻¹ * ∑ g : Sym m t, y (act g b) (g.1 i)

lemma act_mul (g h : Sym m t) (b : Profile m t) : act g (act h b) = act (g * h) b := by
  funext i r
  simp [act, Equiv.Perm.mul_def]

lemma act_box {g : Sym m t} {b : Profile m t} (hb : InBox b) : InBox (act g b) :=
  fun _ _ => hb _ _

lemma leontief_perm (π : Equiv.Perm (Res m)) (x : Res m → ℝ) :
    leontief (fun r => x (π.symm r)) = leontief x := by
  unfold leontief
  apply le_antisymm
  · apply le_inf'
    intro r _
    have := inf'_le (s := univ) (fun r => x (π.symm r)) (mem_univ (π r))
    simpa using this
  · apply le_inf'
    intro r _
    exact inf'_le _ (mem_univ _)

lemma agg_act_map (g : Sym m t) (b : Profile m t) (S : Finset (Owner m t)) :
    agg (act g b) (S.map g.1.toEmbedding) = fun r => agg b S (g.2.symm r) := by
  funext r
  simp [agg, act, sum_map]

lemma agg_act_univ (g : Sym m t) (b : Profile m t) :
    agg (act g b) univ = fun r => agg b univ (g.2.symm r) := by
  funext r
  simp only [agg, act]
  exact Equiv.sum_comp g.1.symm (fun j => b j (g.2.symm r))

lemma sum_map_perm (σ : Equiv.Perm (Owner m t)) (S : Finset (Owner m t)) (f : Owner m t → ℝ) :
    ∑ i ∈ S, f (σ i) = ∑ i ∈ S.map σ.toEmbedding, f i := by
  simp [sum_map]

lemma card_pos : (0 : ℝ) < Fintype.card (Sym m t) := by
  exact_mod_cast Fintype.card_pos

/-- Averaging bound: if every term is at least `L`, the average is at least `L`. -/
lemma avg_ge (f : Sym m t → ℝ) (L : ℝ) (h : ∀ g, L ≤ f g) :
    L ≤ (Fintype.card (Sym m t) : ℝ)⁻¹ * ∑ g, f g := by
  have hc := card_pos (m := m) (t := t)
  have : ∑ _g : Sym m t, L ≤ ∑ g, f g := sum_le_sum fun g _ => h g
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  rw [le_inv_mul_iff₀ hc]
  linarith

lemma avg_le (f : Sym m t → ℝ) (L : ℝ) (h : ∀ g, f g ≤ L) :
    (Fintype.card (Sym m t) : ℝ)⁻¹ * ∑ g, f g ≤ L := by
  have hc := card_pos (m := m) (t := t)
  have : ∑ g, f g ≤ ∑ _g : Sym m t, L := sum_le_sum fun g _ => h g
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  rw [inv_mul_le_iff₀ hc]
  linarith

lemma sum_avg (y : Profile m t → Owner m t → ℝ) (b : Profile m t) (S : Finset (Owner m t)) :
    ∑ i ∈ S, avg y b i =
      (Fintype.card (Sym m t) : ℝ)⁻¹ * ∑ g : Sym m t, ∑ i ∈ S.map g.1.toEmbedding, y (act g b) i := by
  simp only [avg, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  exact sum_map_perm g.1 S _

/-- The averaged rule satisfies the same conditions with the same factor. -/
theorem avg_admissible {y : Profile m t → Owner m t → ℝ} {κ : ℝ} (h : Admissible y κ) :
    Admissible (avg y) κ where
  nonneg b hb i := by
    unfold avg
    exact mul_nonneg (inv_nonneg.2 card_pos.le)
      (sum_nonneg fun g _ => h.nonneg _ (act_box hb) _)
  cover b hb S := by
    rw [sum_avg]
    apply avg_ge
    intro g
    have := h.cover (act g b) (act_box hb) (S.map g.1.toEmbedding)
    rwa [agg_act_map, leontief_perm] at this
  budget b hb := by
    have := sum_avg y b univ
    simp_rw [map_univ_equiv] at this
    rw [this]
    apply avg_le
    intro g
    have := h.budget (act g b) (act_box hb)
    rwa [agg_act_univ, leontief_perm] at this
  dp b δ S hb hδ hS := by
    rw [sum_avg, sum_avg, mul_le_mul_iff_right₀ (inv_pos.2 card_pos)]
    apply sum_le_sum
    intro g _
    have hsub : act g (b - δ) = act g b - act g δ := rfl
    rw [hsub]
    apply h.dp _ _ _ (act_box hb) (fun i r => hδ _ _)
    intro i hi r
    apply hS
    intro hm
    apply hi
    rw [mem_map]
    exact ⟨g.1.symm i, hm, by simp⟩

/-- The averaged rule is invariant under every relabelling. -/
theorem avg_invariant (y : Profile m t → Owner m t → ℝ) (h : Sym m t) (b : Profile m t)
    (i : Owner m t) : avg y (act h b) (h.1 i) = avg y b i := by
  unfold avg
  congr 1
  simp_rw [act_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

theorem avg_fixed (y : Profile m t → Owner m t → ℝ) (h : Sym m t) {b : Profile m t}
    (hb : act h b = b) (i : Owner m t) : avg y b (h.1 i) = avg y b i := by
  have := avg_invariant y h b i
  rwa [hb] at this

/-! ## The three profiles (with `m = n + 1` groups, i.e. `d = n + 2`) -/

variable {n : ℕ}

/-- `P0`: groups `g ≠ 0` have `t` owners reporting one unit of resource `g`; group `0` has one
such owner `(0,0)` and `t - 1` zero reporters; the last owner reports one unit of `none`. -/
def P0 : Profile (n + 1) t
  | .inl (g, k), r => if g = 0 ∧ k.val ≠ 0 then 0 else if r = some g then 1 else 0
  | .inr _, r => if r = none then 1 else 0

/-- `P1`: the zero reporters of group `0` now report one unit of resource `0`. -/
def P1 : Profile (n + 1) t
  | .inl (g, _), r => if r = some g then 1 else 0
  | .inr _, r => if r = none then 1 else 0

/-- `P2`: every group owner reports one unit of every resource except `none`. -/
def P2 : Profile (n + 1) t
  | .inl _, r => if r = none then 0 else 1
  | .inr _, r => if r = none then 1 else 0

lemma box_P0 : InBox (P0 (n := n) (t := t)) := by
  intro i r
  rcases i with ⟨g, k⟩ | u <;> simp only [P0] <;> split_ifs <;> norm_num

lemma box_P1 : InBox (P1 (n := n) (t := t)) := by
  intro i r
  rcases i with ⟨g, k⟩ | u <;> simp only [P1] <;> split_ifs <;> norm_num

lemma box_P2 : InBox (P2 (n := n) (t := t)) := by
  intro i r
  rcases i with ⟨g, k⟩ | u <;> simp only [P2] <;> split_ifs <;> norm_num

lemma le_agg {b : Profile m t} (hb : InBox b) {S : Finset (Owner m t)} {i : Owner m t}
    (hi : i ∈ S) (r : Res m) : b i r ≤ agg b S r :=
  single_le_sum (f := fun j => b j r) (fun j _ => (hb j r).1) hi

lemma one_le_leontief {b : Profile m t} (hb : InBox b) {S : Finset (Owner m t)}
    (h : ∀ r, ∃ i ∈ S, b i r = 1) : 1 ≤ leontief (agg b S) := by
  apply le_inf'
  intro r _
  obtain ⟨i, hi, h1⟩ := h r
  rw [← h1]
  exact le_agg hb hi r

lemma leontief_le_none (x : Res m → ℝ) : leontief x ≤ x none := inf'_le _ (mem_univ _)

lemma agg_univ_none_P0 : agg (P0 (n := n) (t := t)) univ none = 1 := by
  simp [agg, Fintype.sum_sum_type, P0]

lemma agg_univ_none_P2 : agg (P2 (n := n) (t := t)) univ none = 1 := by
  simp [agg, Fintype.sum_sum_type, P2]

lemma leontief_P0 (ht : 0 < t) : leontief (agg (P0 (n := n) (t := t)) univ) = 1 := by
  apply le_antisymm
  · exact (leontief_le_none _).trans agg_univ_none_P0.le
  · apply one_le_leontief box_P0
    intro r
    rcases r with _ | g
    · exact ⟨.inr (), mem_univ _, by simp [P0]⟩
    · exact ⟨.inl (g, ⟨0, ht⟩), mem_univ _, by simp [P0]⟩

lemma leontief_P2 (ht : 0 < t) : leontief (agg (P2 (n := n) (t := t)) univ) = 1 := by
  apply le_antisymm
  · exact (leontief_le_none _).trans agg_univ_none_P2.le
  · apply one_le_leontief box_P2
    intro r
    rcases r with _ | g
    · exact ⟨.inr (), mem_univ _, by simp [P2]⟩
    · exact ⟨.inl (g, ⟨0, ht⟩), mem_univ _, by simp [P2]⟩

/-- Decomposition of a sum over owners. -/
lemma sum_owner (f : Owner (n + 1) t → ℝ) :
    ∑ i, f i = ∑ k : Fin t, (f (.inl (0, k)) + ∑ g : Fin n, f (.inl (g.succ, k))) + f (.inr ()) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_comm]
  simp [Fin.sum_univ_succ]

/-! ## The key inequalities for an invariant admissible rule -/

/-- The swap used at `P0`: resource `0 ↔ none`, owner `(0,0) ↔` last owner. -/
def swap0 (ht : 0 < t) : Sym (n + 1) t :=
  (Equiv.swap (.inl (0, ⟨0, ht⟩)) (.inr ()), Equiv.swap (some 0) none)

lemma act_swap0 (ht : 0 < t) : act (swap0 (n := n) ht) P0 = P0 := by
  funext i r
  simp only [act, swap0, Equiv.symm_swap]
  rcases i with ⟨g, k⟩ | u
  · by_cases hgk : g = 0 ∧ k.val = 0
    · obtain ⟨rfl, hk⟩ := hgk
      have hk' : k = ⟨0, ht⟩ := Fin.ext hk
      subst hk'
      rw [Equiv.swap_apply_left]
      rcases r with _ | g' <;> simp [P0, Equiv.swap_apply_def]
    · have hne : (Sum.inl (g, k) : Owner (n + 1) t) ≠ .inl (0, ⟨0, ht⟩) := by
        intro h; apply hgk; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        exact ⟨h.1, by rw [h.2]⟩
      rw [Equiv.swap_apply_of_ne_of_ne hne (by simp)]
      rcases r with _ | g'
      · simp [P0]
        intro h hg
        exact hgk ⟨hg.symm, h hg.symm⟩
      · simp only [P0, Equiv.swap_apply_def]
        by_cases hg : g = 0
        · subst hg
          have hk : k.val ≠ 0 := fun h => hgk ⟨rfl, h⟩
          simp [hk]
        · by_cases hg' : g' = 0
          · subst hg'; simp [hg, Ne.symm hg]
          · simp [hg, hg']
  · rw [Equiv.swap_apply_right]
    rcases r with _ | g' <;> simp [P0, Equiv.swap_apply_def]

/-- The swap used at `P1`: groups `0 ↔ g` (owners and resources). -/
def swapG (g : Fin (n + 1)) : Sym (n + 1) t :=
  (Equiv.sumCongr (Equiv.prodCongr (Equiv.swap 0 g) (Equiv.refl _)) (Equiv.refl _),
   Equiv.optionCongr (Equiv.swap 0 g))

lemma swap_some {k : ℕ} (a b x : Fin k) :
    Equiv.swap (some a) (some b) (some x) = some (Equiv.swap a b x) :=
  (Option.some_injective _).swap_apply a b x

lemma swap_some_none {k : ℕ} (a b : Fin k) : Equiv.swap (some a) (some b) none = none :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

lemma act_swapG (g : Fin (n + 1)) : act (swapG (t := t) g) P1 = P1 := by
  funext i r
  rcases i with ⟨g', k⟩ | u
  · simp only [act, swapG, Equiv.symm_swap,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, P1]
    rcases r with _ | g'' <;> simp [swap_some, swap_some_none]
  · simp only [act, swapG,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm,
      Equiv.refl_apply, P1]
    rcases r with _ | g'' <;> simp [swap_some, swap_some_none]

lemma P2P1_bounds : ∀ (i : Owner (n + 1) t) r,
    0 ≤ P2 i r - P1 i r ∧ P2 i r - P1 i r ≤ P2 i r := by
  intro i r
  rcases i with ⟨g, k⟩ | u
  · rcases r with _ | g' <;> simp only [P1, P2] <;> split_ifs <;> simp_all
  · simp only [P1, P2]
    split_ifs <;> norm_num

/-- The inequalities extracted from the three profiles. -/
theorem key {Y : Profile (n + 1) t → Owner (n + 1) t → ℝ} {κ : ℝ} (ht : 2 ≤ t)
    (hY : Admissible Y κ) (hinv : ∀ (h : Sym (n + 1) t) (b : Profile (n + 1) t),
      act h b = b → ∀ i, Y b (h.1 i) = Y b i) :
    ∃ β Z : ℝ, ((t : ℝ) - 1) * (2 * β) ≥ t - κ ∧ (n + 1 : ℝ) * β ≤ Z ∧
      (((n : ℝ) + 1) * t - 1) * Z ≤ ((n : ℝ) + 1) * t * (κ - 1) ∧ (n = 0 → 1 ≤ 2 * β) := by
  have ht1 : 0 < t := by omega
  set k0 : Fin t := ⟨0, ht1⟩
  set o00 : Owner (n + 1) t := .inl (0, k0)
  set U : Owner (n + 1) t := .inr ()
  set β := Y P0 o00
  -- symmetry at P0
  have hsym0 : Y P0 U = β := by
    have := hinv (swap0 ht1) P0 (act_swap0 ht1) o00
    rwa [show (swap0 (n := n) ht1).1 o00 = U from Equiv.swap_apply_left _ _] at this
  -- transversal coalitions at P0
  set A : Fin t → ℝ := fun k => ∑ g : Fin n, Y P0 (.inl (g.succ, k))
  have hcov0 : ∀ k : Fin t, 1 ≤ Y P0 U + β + A k := by
    intro k
    set Tk : Finset (Owner (n + 1) t) :=
      insert U (insert o00 (univ.map ⟨fun g : Fin n => (.inl (g.succ, k) : Owner (n + 1) t),
        fun a b h => by simpa using h⟩))
    have hc := hY.cover P0 box_P0 Tk
    have hval : 1 ≤ leontief (agg P0 Tk) := by
      apply one_le_leontief box_P0
      intro r
      rcases r with _ | g
      · exact ⟨U, by simp [Tk], by simp [U, P0]⟩
      · refine Fin.cases ?_ (fun g' => ?_) g
        · exact ⟨o00, by simp [Tk], by simp [o00, k0, P0]⟩
        · exact ⟨.inl (g'.succ, k), by simp [Tk], by simp [P0, Fin.succ_ne_zero]⟩
    have hsum : ∑ i ∈ Tk, Y P0 i = Y P0 U + (β + A k) := by
      simp only [Tk]
      rw [sum_insert (by simp [U, o00]), sum_insert (by simp [o00]), sum_map]
      rfl
    linarith
  have hnonneg0 := hY.nonneg P0 box_P0
  have htot0 : ∑ i, Y P0 i ≤ κ := by
    have := hY.budget P0 box_P0
    rwa [leontief_P0 ht1, mul_one] at this
  have hdec0 := sum_owner (Y P0)
  have hrow : β ≤ ∑ k : Fin t, Y P0 (.inl (0, k)) :=
    single_le_sum (f := fun k => Y P0 (.inl (0, k))) (fun k _ => hnonneg0 _) (mem_univ k0)
  have hA : ((t : ℝ) - 1) * (2 * β) ≥ t - κ := by
    have hsumcov : ∑ _k : Fin t, (1 : ℝ) ≤ ∑ k : Fin t, (Y P0 U + β + A k) :=
      sum_le_sum fun k _ => hcov0 k
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_add_distrib] at hsumcov
    simp only [sum_add_distrib] at hdec0
    have : ∑ k : Fin t, A k = ∑ k : Fin t, ∑ g : Fin n, Y P0 (.inl (g.succ, k)) := rfl
    rw [hsym0] at hsumcov
    have hU := hsym0
    simp only [U] at hU
    nlinarith
  -- P1 and the step P1 → P0
  set G0 : Finset (Owner (n + 1) t) :=
    univ.map ⟨fun k : Fin t => (.inl (0, k) : Owner (n + 1) t), fun a b h => by simpa using h⟩
  have hdp1 : ∑ i ∈ G0, Y P0 i ≤ ∑ i ∈ G0, Y P1 i := by
    have := hY.dp P1 (P1 - P0) G0 box_P1 ?_ ?_
    · rwa [sub_sub_cancel] at this
    · intro i r
      rcases i with ⟨g, k⟩ | u
      · simp only [Pi.sub_apply, P1, P0]
        split_ifs <;> norm_num
      · simp only [Pi.sub_apply, P1, P0]
        split_ifs <;> norm_num
    · intro i hi r
      rcases i with ⟨g, k⟩ | u
      · have hg : g ≠ 0 := by
          rintro rfl; apply hi; simp [G0]
        simp [P1, P0, hg]
      · simp [P1, P0]
  have hG0 : ∑ i ∈ G0, Y P0 i = ∑ k : Fin t, Y P0 (.inl (0, k)) := by simp [G0, sum_map]
  have hG1 : ∑ i ∈ G0, Y P1 i = ∑ k : Fin t, Y P1 (.inl (0, k)) := by simp [G0, sum_map]
  set S : Finset (Owner (n + 1) t) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS1 : ∑ i ∈ S, Y P1 i = (n + 1 : ℝ) * ∑ k : Fin t, Y P1 (.inl (0, k)) := by
    have hrow' : ∀ g : Fin (n + 1), ∀ k : Fin t, Y P1 (.inl (g, k)) = Y P1 (.inl (0, k)) := by
      intro g k
      have := hinv (swapG g) P1 (act_swapG g) (.inl (0, k))
      simpa [swapG] using this
    simp only [S, sum_map, Function.Embedding.coeFn_mk, Fintype.sum_prod_type]
    simp_rw [hrow']
    simp
  -- P2 and the step P2 → P1
  have hdp2 : ∑ i ∈ S, Y P1 i ≤ ∑ i ∈ S, Y P2 i := by
    have := hY.dp P2 (P2 - P1) S box_P2 ?_ ?_
    · rwa [sub_sub_cancel] at this
    · exact fun i r => P2P1_bounds i r
    · intro i hi r
      rcases i with ⟨g, k⟩ | u
      · exact absurd (by simp [S]) hi
      · simp [P1, P2]
  set Z := ∑ i ∈ S, Y P2 i
  have hnonneg2 := hY.nonneg P2 box_P2
  have htot2 : Z + Y P2 U ≤ κ := by
    have := hY.budget P2 box_P2
    rw [leontief_P2 ht1, mul_one, Fintype.sum_sum_type] at this
    simpa [Z, S, sum_map] using this
  have hpair : ∀ gk : Fin (n + 1) × Fin t, 1 ≤ Y P2 (.inl gk) + Y P2 U := by
    intro gk
    have hc := hY.cover P2 box_P2 {.inl gk, U}
    have hval : 1 ≤ leontief (agg P2 {.inl gk, U}) := by
      apply one_le_leontief box_P2
      intro r
      rcases r with _ | g
      · exact ⟨U, by simp, by simp [U, P2]⟩
      · exact ⟨.inl gk, by simp, by simp [P2]⟩
    rw [sum_pair (by simp [U])] at hc
    linarith
  have hZ : (((n : ℝ) + 1) * t - 1) * Z ≤ ((n : ℝ) + 1) * t * (κ - 1) := by
    have hsum : ∑ _gk : Fin (n + 1) × Fin t, (1 : ℝ) ≤
        ∑ gk : Fin (n + 1) × Fin t, (Y P2 (.inl gk) + Y P2 U) :=
      sum_le_sum fun gk _ => hpair gk
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sum_add_distrib] at hsum
    have hZ' : Z = ∑ gk : Fin (n + 1) × Fin t, Y P2 (.inl gk) := by simp [Z, S, sum_map]
    rw [← hZ'] at hsum
    push_cast at hsum
    have hN : (0 : ℝ) ≤ ((n : ℝ) + 1) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left htot2 hN]
  refine ⟨β, Z, hA, ?_, hZ, ?_⟩
  · have h1 : β ≤ ∑ k : Fin t, Y P1 (.inl (0, k)) := by linarith
    nlinarith
  · intro hn
    subst hn
    have := hcov0 k0
    simp only [A, Finset.univ_eq_empty, sum_empty, add_zero] at this
    linarith

/-! ## Main theorem -/

/-- **Proposition (A finite obstruction).** Leontief technology on `d = n + 2` resources,
`(d-1) t + 1` owners with unit boxes, `t ≥ 2`. Every nonnegative covering rule that is
destruction-proof for every coalition has factor at least
`1 + (t-1)((d-1)t-1)/(2t^2+(d-3)t-1)`. No symmetry of `y` is assumed. -/
theorem finite_obstruction (ht : 2 ≤ t) (y : Profile (n + 1) t → Owner (n + 1) t → ℝ) (κ : ℝ)
    (hy : Admissible y κ) :
    1 + ((t : ℝ) - 1) * (((n : ℝ) + 1) * t - 1) / (2 * (t : ℝ) ^ 2 + ((n : ℝ) - 1) * t - 1)
      ≤ κ := by
  obtain ⟨β, Z, hA, hB, hZ, -⟩ :=
    key ht (avg_admissible hy) (fun h b hb i => avg_fixed y h hb i)
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN1 : (0 : ℝ) ≤ ((n : ℝ) + 1) * t - 1 := by nlinarith
  have hD : (0 : ℝ) < 2 * (t : ℝ) ^ 2 + ((n : ℝ) - 1) * t - 1 := by nlinarith
  -- (N-1) β ≤ t (κ-1)
  have h1 : (((n : ℝ) + 1) * t - 1) * β ≤ t * (κ - 1) := by
    have h' : ((n : ℝ) + 1) * ((((n : ℝ) + 1) * t - 1) * β) ≤ ((n : ℝ) + 1) * (t * (κ - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left hB hN1]
    exact le_of_mul_le_mul_left h' (by linarith)
  have h2 : ((t : ℝ) - 1) * (((n : ℝ) + 1) * t - 1) ≤
      (κ - 1) * (2 * (t : ℝ) ^ 2 + ((n : ℝ) - 1) * t - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hA hN1,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * ((t : ℝ) - 1))]
  have h3 : ((t : ℝ) - 1) * (((n : ℝ) + 1) * t - 1) /
      (2 * (t : ℝ) ^ 2 + ((n : ℝ) - 1) * t - 1) ≤ κ - 1 := by
    rw [div_le_iff₀ hD]; linarith
  linarith

/-- **The case `d = 2`** (`n = 0`, `t + 1` owners): factor at least `1 + (t-1)/(2t)`;
with three owners (`t = 2`) this is `5/4`. -/
theorem finite_obstruction_d2 (ht : 2 ≤ t) (y : Profile (0 + 1) t → Owner (0 + 1) t → ℝ)
    (κ : ℝ) (hy : Admissible y κ) : 1 + ((t : ℝ) - 1) / (2 * t) ≤ κ := by
  obtain ⟨β, Z, -, hB, hZ, h0⟩ :=
    key ht (avg_admissible hy) (fun h b hb i => avg_fixed y h hb i)
  have h2b := h0 rfl
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  simp only [Nat.cast_zero, zero_add, one_mul] at hB hZ
  have h1 : ((t : ℝ) - 1) * β ≤ t * (κ - 1) := by nlinarith
  have h3 : ((t : ℝ) - 1) / (2 * t) ≤ κ - 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- Three owners, two resources: factor at least `5/4`. -/
theorem three_owners_five_quarters (y : Profile (0 + 1) 2 → Owner (0 + 1) 2 → ℝ) (κ : ℝ)
    (hy : Admissible y κ) : 5 / 4 ≤ κ := by
  have := finite_obstruction_d2 (le_refl 2) y κ hy
  norm_num at this
  linarith

/-- **Destruction-proof part of Theorem "Exact dimension factors", lower bound.** If a factor
`κ` is achievable on the instance of `finite_obstruction` for every `t ≥ 2`, then
`κ ≥ (d+1)/2` with `d = n + 2`. Hence `D_d^DP ≥ (d+1)/2`. -/
theorem dp_frontier_lower (κ : ℝ)
    (h : ∀ t : ℕ, 2 ≤ t → ∃ y : Profile (n + 1) t → Owner (n + 1) t → ℝ, Admissible y κ) :
    ((n : ℝ) + 3) / 2 ≤ κ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbound : ∀ t : ℕ, 2 ≤ t → ((t : ℝ) - 1) * (((n : ℝ) + 1) * t - 1) ≤
      (κ - 1) * (2 * (t : ℝ) ^ 2 + ((n : ℝ) - 1) * t - 1) := by
    intro t ht
    obtain ⟨y, hy⟩ := h t ht
    have := finite_obstruction ht y κ hy
    have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hD : 0 < 2 * (t : ℝ) ^ 2 + ((n : ℝ) - 1) * t - 1 := by nlinarith
    have h' : ((t : ℝ) - 1) * (((n : ℝ) + 1) * t - 1) /
        (2 * (t : ℝ) ^ 2 + ((n : ℝ) - 1) * t - 1) ≤ κ - 1 := by linarith
    rwa [div_le_iff₀ hD] at h'
  by_contra hlt
  push Not at hlt
  have hη0 : 0 ≤ κ - 1 := by
    have := hbound 2 le_rfl
    norm_num at this
    nlinarith
  set c : ℝ := (n : ℝ) + 2 + (κ - 1) * n
  have hc : 0 ≤ c := by positivity
  have hgap : 0 < (n : ℝ) + 1 - 2 * (κ - 1) := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt (c / ((n : ℝ) + 1 - 2 * (κ - 1)) + 2)
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) < t := by
      have := div_nonneg hc hgap.le
      linarith
    exact_mod_cast this.le
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hb := hbound t ht2
  have hct : c < ((n : ℝ) + 1 - 2 * (κ - 1)) * t := by
    have := (div_lt_iff₀ hgap).1 (by linarith : c / ((n : ℝ) + 1 - 2 * (κ - 1)) < t)
    linarith
  nlinarith [mul_lt_mul_of_pos_right hct (by linarith : (0 : ℝ) < t)]

end Withholding.FiniteObstruction
