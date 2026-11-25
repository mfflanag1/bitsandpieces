import ResultsNash.Rounding

/-!
# From discounted equilibria to a terminal Nash equilibrium

* `LimitData`: a behavioural stationary profile `p` and potentials `φ`
  satisfying the undiscounted identities (6)–(7) of the note on the live
  vertices (those that can reach a terminal).
* `LimitData.toRoundingData`: the averaging step — (6)–(7) imply the
  hypotheses of the rounding lemma.
* `DiscEq γ p W`: a stationary behavioural equilibrium of the `γ`-discounted
  game restricted to the live vertices, written as its first-step identities
  (1)–(2).
* `limitData_of_discounted`: the discount-free bound and the limit `γ → 1`.
* `main`: if discounted stationary equilibria exist for every `γ ∈ (0,1)`
  (the classical Fink–Takahashi theorem, proved with Brouwer's or Kakutani's
  fixed-point theorem, which Mathlib does not have; it is an explicit
  hypothesis here), then every live start vertex has a pure stationary
  terminal Nash equilibrium.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology

namespace TerminatingNash

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Arcs leaving `v`. -/
def outArcs (tail : E → V) (v : V) : Finset E := univ.filter (fun e => tail e = v)

/-- Undiscounted identities (6)–(7) on the live vertices. -/
structure LimitData (tail head : E → V) (owner : V → Fin 2) (c : Fin 2 → E → ℝ)
    (p : E → ℝ) (φ : Fin 2 → V → ℝ) : Prop where
  pos : ∀ i e, 0 < c i e
  term : ∀ i v, IsTerm tail v → φ i v = 0
  p_nonneg : ∀ e, 0 ≤ p e
  p_live : ∀ e, ¬ Reach tail head (head e) → p e = 0
  p_sum : ∀ v, ¬ IsTerm tail v → Reach tail head v → ∑ e ∈ outArcs tail v, p e = 1
  /-- (6): both players' potentials are the `p`-average of one step. -/
  mean : ∀ i v, ¬ IsTerm tail v → Reach tail head v →
    φ i v = ∑ e ∈ outArcs tail v, p e * (c i e + φ i (head e))
  /-- (7): the owner's potential is at most every one-step continuation. -/
  bellman : ∀ e, Reach tail head (head e) →
    φ (owner (tail e)) (tail e) ≤ c (owner (tail e)) e + φ (owner (tail e)) (head e)

section Averaging

variable {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
  {p : E → ℝ} {φ : Fin 2 → V → ℝ}

theorem LimitData.mean_rc (L : LimitData tail head owner c p φ) (i : Fin 2) {v : V}
    (hn : ¬ IsTerm tail v) (hr : Reach tail head v) :
    ∑ e ∈ outArcs tail v, p e * rc tail head c φ i e = 0 := by
  have h1 : ∀ e ∈ outArcs tail v,
      p e * rc tail head c φ i e = p e * (c i e + φ i (head e)) - p e * φ i v := by
    intro e he
    have : tail e = v := (mem_filter.1 he).2
    unfold rc; rw [this]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, L.p_sum v hn hr,
    ← L.mean i v hn hr]
  ring

theorem exists_pos_le {s : Finset E} {p x : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hsum : ∑ e ∈ s, p e = 1) (hmean : ∑ e ∈ s, p e * x e = 0) :
    ∃ e ∈ s, 0 < p e ∧ x e ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  have hne : ∃ e ∈ s, 0 < p e := by
    by_contra h
    push_neg at h
    have : ∑ e ∈ s, p e = 0 :=
      Finset.sum_eq_zero fun e he => le_antisymm (h e he) (hp e)
    linarith
  have hnn : ∀ e ∈ s, 0 ≤ p e * x e := by
    intro e he
    rcases (hp e).lt_or_eq with h | h
    · exact (mul_pos h (hcon e he h)).le
    · rw [← h]; simp
  obtain ⟨e, he, hpe⟩ := hne
  have : 0 < ∑ e ∈ s, p e * x e :=
    Finset.sum_pos' hnn ⟨e, he, mul_pos hpe (hcon e he hpe)⟩
  linarith

theorem exists_pos_ge {s : Finset E} {p x : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hsum : ∑ e ∈ s, p e = 1) (hmean : ∑ e ∈ s, p e * x e = 0) :
    ∃ e ∈ s, 0 < p e ∧ 0 ≤ x e := by
  have hmean' : ∑ e ∈ s, p e * (-x e) = 0 := by
    simp only [mul_neg, Finset.sum_neg_distrib, hmean, neg_zero]
  obtain ⟨e, he, h1, h2⟩ := exists_pos_le hp hsum hmean'
  exact ⟨e, he, h1, by linarith⟩

theorem fin2_other (a j : Fin 2) (h : j ≠ a) : j = 1 - a := by
  revert a j; decide

theorem LimitData.owner_zero (L : LimitData tail head owner c p φ) {v : V}
    (hn : ¬ IsTerm tail v) (hr : Reach tail head v) :
    ∀ e ∈ outArcs tail v, 0 < p e → rc tail head c φ (owner v) e = 0 := by
  have hnn : ∀ e ∈ outArcs tail v, 0 ≤ p e * rc tail head c φ (owner v) e := by
    intro e he
    rcases (L.p_nonneg e).lt_or_eq with h | h
    · have hlive : Reach tail head (head e) := by
        by_contra hc; rw [L.p_live e hc] at h; exact lt_irrefl _ h
      have hb := L.bellman e hlive
      have ht : tail e = v := (mem_filter.1 he).2
      rw [ht] at hb
      unfold rc; rw [ht]
      exact mul_nonneg h.le (by linarith)
    · rw [← h]; simp
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (L.mean_rc (owner v) hn hr)
  intro e he hpe
  have := h0 e he
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hpe.ne'
  · exact h

/-- **Averaging step**: (6)–(7) give the hypotheses of the rounding lemma. -/
theorem LimitData.toRoundingData (L : LimitData tail head owner c p φ) :
    RoundingData tail head owner c φ where
  pos := L.pos
  term := L.term
  owner_nonneg := by
    intro e he
    have := L.bellman e he
    unfold rc; linarith
  both_nonpos := by
    intro v hn hr
    obtain ⟨e, he, hpe, hle⟩ :=
      exists_pos_le L.p_nonneg (L.p_sum v hn hr) (L.mean_rc (1 - owner v) hn hr)
    have ht : tail e = v := (mem_filter.1 he).2
    refine ⟨e, ht, ?_, ?_⟩
    · by_contra hc; rw [L.p_live e hc] at hpe; exact lt_irrefl _ hpe
    · intro j
      by_cases hj : j = owner v
      · rw [hj, L.owner_zero hn hr e he hpe]
      · rw [fin2_other _ _ hj]; exact hle
  other_nonneg := by
    intro v hn hr
    obtain ⟨e, he, -, hge⟩ :=
      exists_pos_ge L.p_nonneg (L.p_sum v hn hr) (L.mean_rc (1 - owner v) hn hr)
    refine ⟨e, (mem_filter.1 he).2, fun j hj => ?_⟩
    rw [fin2_other _ _ hj]; exact hge

/-- Rounding from the limit identities. -/
theorem exists_terminalNE_of_limit [Nonempty E] (L : LimitData tail head owner c p φ)
    (s : V) (hs : Reach tail head s) : ∃ σ, IsTerminalNE tail head owner c s σ :=
  rounding L.toRoundingData s hs

end Averaging

/-! ### Discounted equilibria, the uniform bound, and the limit -/

/-- A stationary behavioural equilibrium of the `γ`-discounted game on the
live vertices, in first-step form: (1) `W` is the discounted cost of `p` for
both players, and (2) no owner gains from a one-step change of arc. Since the
discounted cost of a fixed `p` is the unique solution of (1), this is the
usual notion. -/
structure DiscEq (tail head : E → V) (owner : V → Fin 2) (c : Fin 2 → E → ℝ) (γ : ℝ)
    (p : E → ℝ) (W : Fin 2 → V → ℝ) : Prop where
  term : ∀ i v, IsTerm tail v → W i v = 0
  p_nonneg : ∀ e, 0 ≤ p e
  p_live : ∀ e, ¬ Reach tail head (head e) → p e = 0
  p_sum : ∀ v, ¬ IsTerm tail v → Reach tail head v → ∑ e ∈ outArcs tail v, p e = 1
  value : ∀ i v, ¬ IsTerm tail v → Reach tail head v →
    W i v = ∑ e ∈ outArcs tail v, p e * (c i e + γ * W i (head e))
  bellman : ∀ e, Reach tail head (head e) →
    W (owner (tail e)) (tail e) ≤ c (owner (tail e)) e + γ * W (owner (tail e)) (head e)

section Discounted

variable {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}

theorem Walk.reach_head_of_mem {v : V} {l : List E} (h : Walk tail head v l) :
    ∀ e ∈ l, Reach tail head (head e) := by
  induction h with
  | nil _ => simp
  | @cons e l hl ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hl.reach
    · exact ih x hx

theorem reach_tail {e : E} (h : Reach tail head (head e)) : Reach tail head (tail e) := by
  obtain ⟨l, hl⟩ := h; exact ⟨e :: l, Walk.cons hl⟩

theorem term_reach {v : V} (h : IsTerm tail v) : Reach tail head v := ⟨[], Walk.nil h⟩

/-- Live-vertex truncation of a value function. -/
noncomputable def trunc (tail head : E → V) (W : Fin 2 → V → ℝ) : Fin 2 → V → ℝ :=
  open Classical in fun i v => if Reach tail head v then W i v else 0

theorem trunc_live {W : Fin 2 → V → ℝ} {i : Fin 2} {v : V} (h : Reach tail head v) :
    trunc tail head W i v = W i v := by
  unfold trunc; rw [if_pos h]

theorem DiscEq.trunc {γ : ℝ} {p : E → ℝ} {W : Fin 2 → V → ℝ}
    (D : DiscEq tail head owner c γ p W) : DiscEq tail head owner c γ p (trunc tail head W) where
  term i v h := by rw [trunc_live (term_reach h)]; exact D.term i v h
  p_nonneg := D.p_nonneg
  p_live := D.p_live
  p_sum := D.p_sum
  value i v hn hr := by
    rw [trunc_live hr, D.value i v hn hr]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : Reach tail head (head e)
    · rw [trunc_live h]
    · rw [D.p_live e h]; simp
  bellman e h := by
    rw [trunc_live h, trunc_live (reach_tail h)]; exact D.bellman e h

variable {γ : ℝ} {p : E → ℝ} {W : Fin 2 → V → ℝ}

/-- Minimum principle: discounted costs are nonnegative on live vertices. -/
theorem DiscEq.nonneg (pos : ∀ i e, 0 < c i e) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : DiscEq tail head owner c γ p W) (i : Fin 2) :
    ∀ v, Reach tail head v → 0 ≤ W i v := by
  intro v hv
  classical
  set S := univ.filter (fun x => Reach tail head x)
  obtain ⟨u, hu, hmin⟩ := S.exists_min_image (W i) ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩
  have hur : Reach tail head u := (mem_filter.1 hu).2
  suffices 0 ≤ W i u from le_trans this (hmin v (mem_filter.2 ⟨mem_univ _, hv⟩))
  by_cases ht : IsTerm tail u
  · rw [D.term i u ht]
  · have hval := D.value i u ht hur
    have hge : ∀ e ∈ outArcs tail u, p e * (γ * W i u) ≤ p e * (c i e + γ * W i (head e)) := by
      intro e _
      by_cases hh : Reach tail head (head e)
      · have := hmin (head e) (mem_filter.2 ⟨mem_univ _, hh⟩)
        have := pos i e
        exact mul_le_mul_of_nonneg_left (by nlinarith) (D.p_nonneg e)
      · rw [D.p_live e hh]; simp
    have hsum := Finset.sum_le_sum hge
    rw [← Finset.sum_mul, D.p_sum u ht hur, ← hval] at hsum
    nlinarith

/-- Maximum principle: on a shared play, costs are within the factor `K`. -/
theorem DiscEq.compare (hγ0 : 0 < γ) (hγ1 : γ < 1) (D : DiscEq tail head owner c γ p W)
    {K : ℝ} (hK : ∀ i j e, c j e ≤ K * c i e) (i j : Fin 2) :
    ∀ v, Reach tail head v → W j v ≤ K * W i v := by
  intro v hv
  classical
  set S := univ.filter (fun x => Reach tail head x)
  let F := fun x => W j x - K * W i x
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image F ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩
  have hur : Reach tail head u := (mem_filter.1 hu).2
  suffices F u ≤ 0 by
    have := hmax v (mem_filter.2 ⟨mem_univ _, hv⟩)
    simp only [F] at this ⊢
    linarith
  by_cases ht : IsTerm tail u
  · simp only [F]; rw [D.term j u ht, D.term i u ht]; simp
  · have hFu : F u = ∑ e ∈ outArcs tail u,
        p e * ((c j e - K * c i e) + γ * F (head e)) := by
      simp only [F]
      rw [D.value j u ht hur, D.value i u ht hur, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    have hle : ∀ e ∈ outArcs tail u,
        p e * ((c j e - K * c i e) + γ * F (head e)) ≤ p e * (γ * F u) := by
      intro e _
      by_cases hh : Reach tail head (head e)
      · have h1 := hmax (head e) (mem_filter.2 ⟨mem_univ _, hh⟩)
        have h2 := hK i j e
        exact mul_le_mul_of_nonneg_left (by nlinarith) (D.p_nonneg e)
      · rw [D.p_live e hh]; simp
    have hsum := Finset.sum_le_sum hle
    rw [← Finset.sum_mul, D.p_sum u ht hur, ← hFu] at hsum
    nlinarith

/-- Bound along a fixed walk: `B [] = 0`, `B (e :: l) = K * (C + B l)`. -/
def walkBound (K C : ℝ) : List E → ℝ
  | [] => 0
  | _ :: l => K * (C + walkBound K C l)

theorem walkBound_nonneg {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ l : List E, 0 ≤ walkBound K C l
  | [] => le_refl _
  | _ :: l => mul_nonneg hK (add_nonneg hC (walkBound_nonneg hK hC l))

/-- **Discount-free bound** (5): along any walk to a terminal, both players'
discounted costs are bounded independently of `γ`. -/
theorem DiscEq.bound (pos : ∀ i e, 0 < c i e) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : DiscEq tail head owner c γ p W) {K C : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i j e, c j e ≤ K * c i e) (hC : ∀ i e, c i e ≤ C) :
    ∀ {v : V} {l : List E}, Walk tail head v l → ∀ j, W j v ≤ walkBound K C l := by
  intro v l h
  induction h with
  | nil ht => intro j; rw [D.term j _ ht]; rfl
  | @cons e l hl ih =>
    intro j
    have hh : Reach tail head (head e) := hl.reach
    set o := owner (tail e)
    have hb := D.bellman e hh
    have hnn := D.nonneg pos hγ0 hγ1 o (head e) hh
    have h1 : W o (tail e) ≤ C + walkBound K C l := by
      have := ih o
      have := hC o e
      nlinarith
    have h2 := D.compare hγ0 hγ1 hK o j (tail e) (reach_tail hh)
    show W j (tail e) ≤ K * (C + walkBound K C l)
    nlinarith

end Discounted

section Limit

variable {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}

theorem exists_ratio_bound (pos : ∀ i e, 0 < c i e) :
    ∃ K, 0 ≤ K ∧ ∀ i j e, c j e ≤ K * c i e := by
  refine ⟨∑ e, ∑ i, ∑ j, c j e / c i e, ?_, ?_⟩
  · exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (div_pos (pos j e) (pos i e)).le
  · intro i j e
    have hle : c j e / c i e ≤ ∑ e, ∑ i, ∑ j, c j e / c i e := by
      have h1 : c j e / c i e ≤ ∑ j', c j' e / c i e :=
        Finset.single_le_sum (f := fun j' => c j' e / c i e)
          (fun j' _ => (div_pos (pos j' e) (pos i e)).le) (mem_univ j)
      have h2 : ∑ j', c j' e / c i e ≤ ∑ i', ∑ j', c j' e / c i' e :=
        Finset.single_le_sum (f := fun i' => ∑ j', c j' e / c i' e)
          (fun i' _ => Finset.sum_nonneg fun j' _ => (div_pos (pos j' e) (pos i' e)).le)
          (mem_univ i)
      have h3 : ∑ i', ∑ j', c j' e / c i' e ≤ ∑ e', ∑ i', ∑ j', c j' e' / c i' e' :=
        Finset.single_le_sum (f := fun e' => ∑ i', ∑ j', c j' e' / c i' e')
          (fun e' _ => Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ =>
            (div_pos (pos j' e') (pos i' e')).le) (mem_univ e)
      linarith
    have hci := pos i e
    calc c j e = c j e / c i e * c i e := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hle hci.le

theorem exists_cost_bound (pos : ∀ i e, 0 < c i e) : ∃ C, 0 ≤ C ∧ ∀ i e, c i e ≤ C := by
  refine ⟨∑ e, ∑ i, c i e, Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ =>
    (pos i e).le, fun i e => ?_⟩
  have h1 : c i e ≤ ∑ i', c i' e :=
    Finset.single_le_sum (f := fun i' => c i' e) (fun i' _ => (pos i' e).le) (mem_univ i)
  have h2 : ∑ i', c i' e ≤ ∑ e', ∑ i', c i' e' :=
    Finset.single_le_sum (f := fun e' => ∑ i', c i' e')
      (fun e' _ => Finset.sum_nonneg fun i' _ => (pos i' e').le) (mem_univ e)
  linarith

/-- A `γ`-independent bound `M` on discounted costs at all vertices, after
truncation to the live set. -/
theorem uniform_bound (pos : ∀ i e, 0 < c i e) :
    ∃ M, ∀ γ p W, 0 < γ → γ < 1 → DiscEq tail head owner c γ p W →
      ∀ i v, 0 ≤ trunc tail head W i v ∧ trunc tail head W i v ≤ M := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_ratio_bound pos
  obtain ⟨C, hC0, hC⟩ := exists_cost_bound pos
  let β : V → ℝ := fun v =>
    if h : Reach tail head v then walkBound K C (Classical.choose h) else 0
  have hβ0 : ∀ v, 0 ≤ β v := by
    intro v; simp only [β]; split_ifs
    · exact walkBound_nonneg hK0 hC0 _
    · exact le_refl _
  refine ⟨∑ v, β v, fun γ p W hγ0 hγ1 D i v => ?_⟩
  by_cases hv : Reach tail head v
  · rw [trunc_live hv]
    refine ⟨D.nonneg pos hγ0 hγ1 i v hv, ?_⟩
    have h1 : W i v ≤ β v := by
      simp only [β, dif_pos hv]
      exact D.bound pos hγ0 hγ1 hK0 hK hC (Classical.choose_spec hv) i
    have h2 : β v ≤ ∑ v, β v :=
      Finset.single_le_sum (f := β) (fun v _ => hβ0 v) (mem_univ v)
    linarith
  · unfold trunc; rw [if_neg hv]
    exact ⟨le_refl _, Finset.sum_nonneg fun v _ => hβ0 v⟩

theorem p_le_one {γ : ℝ} {p : E → ℝ} {W : Fin 2 → V → ℝ}
    (D : DiscEq tail head owner c γ p W) (e : E) : p e ≤ 1 := by
  by_cases hh : Reach tail head (head e)
  · have hr := reach_tail hh
    have hn : ¬ IsTerm tail (tail e) := fun h => h e rfl
    rw [← D.p_sum (tail e) hn hr]
    exact Finset.single_le_sum (f := p) (fun e _ => D.p_nonneg e)
      (mem_filter.2 ⟨mem_univ _, rfl⟩)
  · rw [D.p_live e hh]; exact zero_le_one

/-- The discount sequence `γ n = 1 - 1/(n+2)`. -/
noncomputable def gam (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹

theorem gam_pos (n : ℕ) : 0 < gam n := by
  unfold gam
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

theorem gam_lt_one (n : ℕ) : gam n < 1 := by
  unfold gam
  have : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
  linarith

theorem tendsto_gam : Tendsto gam atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at this
  exact this

/-- **Limit step**: discounted equilibria for all `γ < 1` yield the
undiscounted identities (6)–(7). -/
theorem limitData_of_discounted (pos : ∀ i e, 0 < c i e)
    (hfix : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ p W, DiscEq tail head owner c γ p W) :
    ∃ p φ, LimitData tail head owner c p φ := by
  classical
  obtain ⟨M, hM⟩ := uniform_bound (tail := tail) (head := head) (owner := owner) pos
  choose P W hD using fun n => hfix (gam n) (gam_pos n) (gam_lt_one n)
  let x : ℕ → (E → ℝ) × (Fin 2 → V → ℝ) := fun n => (P n, trunc tail head (W n))
  have hDx : ∀ n, DiscEq tail head owner c (gam n) (x n).1 (x n).2 := fun n => (hD n).trunc
  let S : Set ((E → ℝ) × (Fin 2 → V → ℝ)) :=
    (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 M)
  have hS : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hxS : ∀ n, x n ∈ S := by
    intro n
    refine ⟨fun e _ => ⟨(hD n).p_nonneg e, p_le_one (hD n) e⟩, fun i _ v _ => ?_⟩
    exact hM _ _ _ (gam_pos n) (gam_lt_one n) (hD n) i v
  obtain ⟨a, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq hxS
  have hfst : Tendsto (fun k => (x (ψ k)).1) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp hlim
  have hsnd : Tendsto (fun k => (x (ψ k)).2) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp hlim
  have hp : ∀ e, Tendsto (fun k => (x (ψ k)).1 e) atTop (𝓝 (a.1 e)) := fun e =>
    tendsto_pi_nhds.1 hfst e
  have hW : ∀ i v, Tendsto (fun k => (x (ψ k)).2 i v) atTop (𝓝 (a.2 i v)) := fun i v =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hsnd i) v
  have hg : Tendsto (fun k => gam (ψ k)) atTop (𝓝 1) :=
    tendsto_gam.comp hψ.tendsto_atTop
  refine ⟨a.1, a.2, ⟨pos, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i v h
    exact tendsto_nhds_unique (hW i v)
      (tendsto_const_nhds.congr fun k => ((hDx (ψ k)).term i v h).symm)
  · intro e
    exact ge_of_tendsto' (hp e) fun k => (hDx (ψ k)).p_nonneg e
  · intro e h
    exact tendsto_nhds_unique (hp e)
      (tendsto_const_nhds.congr fun k => ((hDx (ψ k)).p_live e h).symm)
  · intro v hn hr
    have h1 : Tendsto (fun k => ∑ e ∈ outArcs tail v, (x (ψ k)).1 e) atTop
        (𝓝 (∑ e ∈ outArcs tail v, a.1 e)) := tendsto_finset_sum _ fun e _ => hp e
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr fun k => ((hDx (ψ k)).p_sum v hn hr).symm)
  · intro i v hn hr
    have h1 : Tendsto (fun k => ∑ e ∈ outArcs tail v,
        (x (ψ k)).1 e * (c i e + gam (ψ k) * (x (ψ k)).2 i (head e))) atTop
        (𝓝 (∑ e ∈ outArcs tail v, a.1 e * (c i e + 1 * a.2 i (head e)))) :=
      tendsto_finset_sum _ fun e _ =>
        (hp e).mul (tendsto_const_nhds.add (hg.mul (hW i (head e))))
    have h2 := tendsto_nhds_unique (hW i v)
      (h1.congr fun k => ((hDx (ψ k)).value i v hn hr).symm)
    simpa using h2
  · intro e h
    have h1 : Tendsto (fun k => c (owner (tail e)) e +
        gam (ψ k) * (x (ψ k)).2 (owner (tail e)) (head e)) atTop
        (𝓝 (c (owner (tail e)) e + 1 * a.2 (owner (tail e)) (head e))) :=
      tendsto_const_nhds.add (hg.mul (hW _ _))
    have := le_of_tendsto_of_tendsto' (hW (owner (tail e)) (tail e)) h1
      fun k => (hDx (ψ k)).bellman e h
    simpa using this

/-- **Main theorem (conditional on discounted equilibrium existence).**
Let a finite two-player shortest-path game have strictly positive arc costs
for both players. Assume that for every `γ ∈ (0,1)` the `γ`-discounted game
restricted to vertices that can reach a terminal has a stationary behavioural
equilibrium (Fink 1964, Takahashi 1964; a Brouwer/Kakutani fixed point, not
in Mathlib). Then from every start `s` that can reach a terminal there is a
pure stationary Nash equilibrium whose play reaches a terminal. -/
theorem main [Nonempty E] (pos : ∀ i e, 0 < c i e)
    (hfix : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ p W, DiscEq tail head owner c γ p W)
    (s : V) (hs : Reach tail head s) : ∃ σ, IsTerminalNE tail head owner c s σ := by
  obtain ⟨p, φ, L⟩ := limitData_of_discounted pos hfix
  exact exists_terminalNE_of_limit L s hs

end Limit

end TerminatingNash
