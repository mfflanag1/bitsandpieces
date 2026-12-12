import ResultsNash.Limit

open scoped BigOperators
open Finset

namespace TerminatingNash

/-- Algebraic part of the joint Brouwer-map construction.
Fixing the normalized gain update and having zero expected gain forces
every unnormalized owner gain to be nonpositive. -/
theorem owner_gain_nonpos_of_normalized_fixed
    {A : Type*} [Fintype A] (p d : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (havg : ∑ a, p a * d a = 0)
    (hfix : ∀ a, (p a + max 0 (d a)) /
      (1 + ∑ b, max 0 (d b)) = p a) :
    ∀ a, d a ≤ 0 := by
  classical
  let T : ℝ := ∑ b, max 0 (d b)
  have hT : 0 ≤ T := Finset.sum_nonneg fun a _ => le_max_left 0 (d a)
  have hT1 : 1 + T ≠ 0 := by linarith
  have hgain (a : A) : max 0 (d a) = p a * T := by
    have h := (div_eq_iff hT1).mp (hfix a)
    change p a + max 0 (d a) = p a * (1 + T) at h
    linarith only [h, mul_add (p a) 1 T, mul_one (p a)]
  by_cases hzero : T = 0
  · intro a
    have h := hgain a
    rw [hzero, mul_zero] at h
    exact (le_max_right 0 (d a)).trans_eq h
  · have hpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    have hprod (a : A) (hpa : 0 < p a) : 0 < d a := by
      by_contra! h
      have h' := hgain a
      rw [max_eq_left h] at h'
      exact (ne_of_gt (mul_pos hpa hpos)) h'.symm
    have hterms (a : A) : 0 ≤ p a * d a := by
      rcases (hp a).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · exact (mul_pos h (hprod a h)).le
    obtain ⟨a, ha⟩ : ∃ a, 0 < p a := by
      by_contra! h
      have hz : ∀ a, p a = 0 := fun a => le_antisymm (h a) (hp a)
      simp [hz] at hsum
    have ha' : 0 < p a * d a := mul_pos ha (hprod a ha)
    have hle : p a * d a ≤ ∑ b, p b * d b :=
      Finset.single_le_sum (fun b _ => hterms b) (Finset.mem_univ a)
    linarith

#print axioms owner_gain_nonpos_of_normalized_fixed

end TerminatingNash

open Finset

namespace TerminatingNash

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Extend the distribution at v by zero over arcs whose tail is not v.
The hypothesis p_live separately forces zero on arcs with dead heads. -/
def localProbability (tail : E → V) (p : E → ℝ) (v : V) (e : E) : ℝ :=
  if tail e = v then p e else 0

/-- Only the available arcs of the live subgame participate in the update. -/
noncomputable def localOwnerGain (tail head : E → V) (owner : V → Fin 2)
    (c : Fin 2 → E → ℝ) (γ : ℝ) (W : Fin 2 → V → ℝ) (v : V) (e : E) : ℝ :=
  open Classical in
  if tail e = v ∧ Reach tail head (head e) then
    W (owner v) v - (c (owner v) e + γ * W (owner v) (head e))
  else 0

/-- Paper bridge's exact matched interface: if the values satisfy the joint
map's fixed-point equations, the normalized owner update implies Bellman. -/
theorem discEq_of_joint_fixed
    {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
    {γ : ℝ} {p : E → ℝ} {W : Fin 2 → V → ℝ}
    (term : ∀ i v, IsTerm tail v → W i v = 0)
    (pnonneg : ∀ e, 0 ≤ p e)
    (plive : ∀ e, ¬ Reach tail head (head e) → p e = 0)
    (psum : ∀ v, ¬ IsTerm tail v → Reach tail head v →
      ∑ e ∈ outArcs tail v, p e = 1)
    (value : ∀ i v, ¬ IsTerm tail v → Reach tail head v →
      W i v = ∑ e ∈ outArcs tail v, p e * (c i e + γ * W i (head e)))
    (pfix : ∀ v, ¬ IsTerm tail v → Reach tail head v →
      ∀ e, (localProbability tail p v e +
        max 0 (localOwnerGain tail head owner c γ W v e)) /
        (1 + ∑ a, max 0 (localOwnerGain tail head owner c γ W v a)) =
        localProbability tail p v e) :
    DiscEq tail head owner c γ p W := by
  classical
  refine ⟨term, pnonneg, plive, psum, value, ?_⟩
  intro e he
  let v := tail e
  have hn : ¬ IsTerm tail v := fun h => h e rfl
  have hr : Reach tail head v := reach_tail he
  have hpn (a : E) : 0 ≤ localProbability tail p v a := by
    unfold localProbability
    split_ifs
    · exact pnonneg a
    · exact le_refl _
  have hps : ∑ a, localProbability tail p v a = 1 := by
    simpa only [localProbability, outArcs, Finset.sum_filter] using psum v hn hr
  have hweighted (a : E) :
      localProbability tail p v a * localOwnerGain tail head owner c γ W v a =
        if tail a = v then p a * (W (owner v) v -
          (c (owner v) a + γ * W (owner v) (head a))) else 0 := by
    by_cases hta : tail a = v
    · by_cases hla : Reach tail head (head a)
      · simp [localProbability, localOwnerGain, hta, hla]
      · simp [localProbability, localOwnerGain, hta, hla, plive a hla]
    · simp [localProbability, localOwnerGain, hta]
  have hmean :
      ∑ a, localProbability tail p v a * localOwnerGain tail head owner c γ W v a = 0 := by
    simp_rw [hweighted]
    rw [← Finset.sum_filter]
    change (∑ a ∈ outArcs tail v, p a * (W (owner v) v -
      (c (owner v) a + γ * W (owner v) (head a)))) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, psum v hn hr, one_mul,
      ← value (owner v) v hn hr, sub_self]
  have h := owner_gain_nonpos_of_normalized_fixed _ _ hpn hps hmean (pfix v hn hr) e
  have hgain : localOwnerGain tail head owner c γ W v e =
      W (owner v) v - (c (owner v) e + γ * W (owner v) (head e)) := by
    simp [localOwnerGain, v, he]
  rw [hgain] at h
  exact sub_nonpos.mp h

#print axioms discEq_of_joint_fixed

end TerminatingNash
open Finset

namespace TerminatingNash
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev DiscAmbient (V E : Type*) := (E → ℝ) × (Fin 2 → V → ℝ)

/-- The Nash-gain and first-step updates, defined on the whole ambient space.
Factoring through the constraint set is a separate claim. -/
noncomputable def jointStep (tail head : E → V) (owner : V → Fin 2)
    (c : Fin 2 → E → ℝ) (γ : ℝ) (x : DiscAmbient V E) : DiscAmbient V E :=
  open Classical in
  (fun e => if Reach tail head (head e) then
    (x.1 e + max 0 (localOwnerGain tail head owner c γ x.2 (tail e) e)) /
      (1 + ∑ a, max 0 (localOwnerGain tail head owner c γ x.2 (tail e) a))
    else 0,
   fun i v => if ¬ IsTerm tail v ∧ Reach tail head v then
    ∑ e ∈ outArcs tail v, x.1 e * (c i e + γ * x.2 i (head e))
    else 0)

theorem continuous_jointStep (tail head : E → V) (owner : V → Fin 2)
    (c : Fin 2 → E → ℝ) (γ : ℝ) : Continuous (jointStep tail head owner c γ) := by
  classical
  have hp (e : E) : Continuous (fun x : DiscAmbient V E => x.1 e) := by
    fun_prop
  have hw (i : Fin 2) (v : V) : Continuous (fun x : DiscAmbient V E => x.2 i v) := by
    fun_prop
  have hgain (v : V) (e : E) : Continuous
      (fun x : DiscAmbient V E => max 0 (localOwnerGain tail head owner c γ x.2 v e)) := by
    apply continuous_const.max
    unfold localOwnerGain
    split_ifs
    · exact (hw _ _).sub (continuous_const.add (continuous_const.mul (hw _ _)))
    · exact continuous_const
  unfold jointStep
  refine Continuous.prodMk (continuous_pi fun e => ?_) (continuous_pi fun i => continuous_pi fun v => ?_)
  · split_ifs
    · refine ((hp e).add (hgain _ e)).div
        (continuous_const.add (continuous_finsetSum _ fun a _ => hgain _ a)) ?_
      intro x
      have hs : 0 ≤ ∑ a, max 0 (localOwnerGain tail head owner c γ x.2 (tail e) a) :=
        Finset.sum_nonneg fun a _ => le_max_left _ _
      linarith
    · exact continuous_const
  · split_ifs
    · exact continuous_finsetSum _ fun e _ =>
        (hp e).mul (continuous_const.add (continuous_const.mul (hw _ _)))
    · exact continuous_const

#print axioms continuous_jointStep

end TerminatingNash
open Finset

namespace TerminatingNash
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Product of local simplices with a box of bounded value vectors. -/
structure JointFeasible (tail head : E → V) (C : ℝ) (x : DiscAmbient V E) : Prop where
  term : ∀ i v, IsTerm tail v → x.2 i v = 0
  pnonneg : ∀ e, 0 ≤ x.1 e
  plive : ∀ e, ¬ Reach tail head (head e) → x.1 e = 0
  psum : ∀ v, ¬ IsTerm tail v → Reach tail head v → ∑ e ∈ outArcs tail v, x.1 e = 1
  wmem : ∀ i v, x.2 i v ∈ Set.Icc 0 C

theorem discEq_of_jointStep_fixed
    {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
    {γ C : ℝ} {x : DiscAmbient V E}
    (hx : JointFeasible tail head C x) (hfix : jointStep tail head owner c γ x = x) :
    DiscEq tail head owner c γ x.1 x.2 := by
  classical
  refine discEq_of_joint_fixed hx.term hx.pnonneg hx.plive hx.psum ?_ ?_
  · intro i v ht hr
    have h := congrArg (fun y : DiscAmbient V E => y.2 i v) hfix
    simpa [jointStep, ht, hr] using h.symm
  · intro v _ _ e
    by_cases ht : tail e = v
    · by_cases hh : Reach tail head (head e)
      · have h := congrArg (fun y : DiscAmbient V E => y.1 e) hfix
        simpa [jointStep, hh, ht, localProbability] using h
      · simp [localProbability, localOwnerGain, ht, hh, hx.plive _ hh]
    · simp [localProbability, localOwnerGain, ht]

#print axioms discEq_of_jointStep_fixed

end TerminatingNash
open Finset

namespace TerminatingNash
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The continuous joint update preserves its feasible probability/value domain. -/
theorem jointStep_feasible
    {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
    {γ C : ℝ} {x : DiscAmbient V E}
    (hx : JointFeasible tail head C x) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hcost : ∀ i e, 0 ≤ c i e ∧ c i e + γ * C ≤ C) :
    JointFeasible tail head C (jointStep tail head owner c γ x) := by
  classical
  have Tnonneg (v : V) :
      0 ≤ ∑ a, max 0 (localOwnerGain tail head owner c γ x.2 v a) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    simp [jointStep, hv]
  · intro e
    dsimp [jointStep]
    split_ifs
    · apply div_nonneg
      · exact add_nonneg (hx.pnonneg e) (le_max_left _ _)
      · linarith [Tnonneg (tail e)]
    · exact le_refl _
  · intro e hh
    simp [jointStep, hh]
  · intro v hv hrv
    let g : E → ℝ := fun a => max 0 (localOwnerGain tail head owner c γ x.2 v a)
    let S : ℝ := ∑ a, g a
    have hS : 0 ≤ S := Tnonneg v
    have hsame (a : E) (ha : a ∈ outArcs tail v) :
        (jointStep tail head owner c γ x).1 a = (x.1 a + g a) / (1 + S) := by
      have hta := (Finset.mem_filter.1 ha).2
      by_cases hA : Reach tail head (head a)
      · simp [jointStep, hA, hta, g, S]
      · simp [jointStep, hA, hx.plive _ hA, localOwnerGain, g]
    have hgsum : ∑ a ∈ outArcs tail v, g a = S := by
      unfold S outArcs
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : tail a = v
      · simp [ha]
      · simp [ha, localOwnerGain, g]
    calc
      _ = ∑ a ∈ outArcs tail v, (x.1 a + g a) / (1 + S) :=
        Finset.sum_congr rfl hsame
      _ = ((∑ a ∈ outArcs tail v, x.1 a) + ∑ a ∈ outArcs tail v, g a) / (1 + S) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = 1 := by rw [hx.psum v hv hrv, hgsum, div_self (by linarith : 1 + S ≠ 0)]
  · intro i v
    by_cases h : ¬ IsTerm tail v ∧ Reach tail head v
    · simp only [jointStep, if_pos h, Set.mem_Icc]
      constructor
      · apply Finset.sum_nonneg
        exact fun e _ => mul_nonneg (hx.pnonneg e) (add_nonneg (hcost i e).1
          (mul_nonneg hγ (hx.wmem i (head e)).1))
      · calc
          _ ≤ ∑ e ∈ outArcs tail v, x.1 e * C := by
            apply Finset.sum_le_sum
            exact fun e _ => mul_le_mul_of_nonneg_left
              ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.wmem i (head e)).2 hγ)).trans
                (hcost i e).2) (hx.pnonneg e)
          _ = C := by rw [← Finset.sum_mul, hx.psum v h.1 h.2, one_mul]
    · simp [jointStep, h, hC]

#print axioms jointStep_feasible

end TerminatingNash
open Finset

namespace TerminatingNash
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def jointDomain (tail head : E → V) (C : ℝ) : Set (DiscAmbient V E) :=
  {x | JointFeasible tail head C x}

theorem jointDomain_convex (tail head : E → V) (C : ℝ) :
    Convex ℝ (jointDomain tail head C) := by
  intro x hx y hy a b ha hb hab
  change JointFeasible tail head C x at hx
  change JointFeasible tail head C y at hy
  change JointFeasible tail head C (a • x + b • y)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    change a * x.2 i v + b * y.2 i v = 0
    simp [hx.term i v hv, hy.term i v hv]
  · intro e
    change 0 ≤ a * x.1 e + b * y.1 e
    exact add_nonneg (mul_nonneg ha (hx.pnonneg e)) (mul_nonneg hb (hy.pnonneg e))
  · intro e he
    change a * x.1 e + b * y.1 e = 0
    simp [hx.plive e he, hy.plive e he]
  · intro v hv hr
    change (∑ e ∈ outArcs tail v, (a * x.1 e + b * y.1 e)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hx.psum v hv hr, hy.psum v hv hr, mul_one, mul_one, hab]
  · intro i v
    change a * x.2 i v + b * y.2 i v ∈ Set.Icc 0 C
    refine ⟨add_nonneg (mul_nonneg ha (hx.wmem i v).1) (mul_nonneg hb (hy.wmem i v).1), ?_⟩
    calc
      _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left (hx.wmem i v).2 ha)
        (mul_le_mul_of_nonneg_left (hy.wmem i v).2 hb)
      _ = C := by rw [← add_mul, hab, one_mul]

theorem jointDomain_closed (tail head : E → V) (C : ℝ) :
    IsClosed (jointDomain tail head C) := by
  classical
  have hdesc : jointDomain tail head C =
      (⋂ i, ⋂ v, ⋂ _ : IsTerm tail v, {x : DiscAmbient V E | x.2 i v = 0}) ∩
      (⋂ e, {x : DiscAmbient V E | 0 ≤ x.1 e}) ∩
      (⋂ e, ⋂ _ : ¬ Reach tail head (head e), {x : DiscAmbient V E | x.1 e = 0}) ∩
      (⋂ v, ⋂ _ : ¬ IsTerm tail v, ⋂ _ : Reach tail head v,
        {x : DiscAmbient V E | ∑ e ∈ outArcs tail v, x.1 e = 1}) ∩
      (⋂ i, ⋂ v, {x : DiscAmbient V E | x.2 i v ∈ Set.Icc 0 C}) := by
    ext x
    simp only [jointDomain, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨⟨⟨⟨h.term, h.pnonneg⟩, h.plive⟩, h.psum⟩, h.wmem⟩
    · rintro ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩
      exact ⟨h1,h2,h3,h4,h5⟩
  have hp (e : E) : Continuous (fun x : DiscAmbient V E => x.1 e) := by fun_prop
  have hw (i : Fin 2) (v : V) : Continuous (fun x : DiscAmbient V E => x.2 i v) := by fun_prop
  rw [hdesc]
  refine ((((isClosed_iInter fun i => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (hw i v) continuous_const).inter
    (isClosed_iInter fun e => isClosed_le continuous_const (hp e))).inter
    (isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_eq (hp e) continuous_const)).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_finsetSum _ fun e _ => hp e) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun v => isClosed_Icc.preimage (hw i v))

theorem jointDomain_compact (tail head : E → V) (C : ℝ) :
    IsCompact (jointDomain tail head C) := by
  classical
  let S : Set (DiscAmbient V E) :=
    (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
     (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 C)
  have hS : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  apply hS.of_isClosed_subset (jointDomain_closed tail head C)
  intro x hx
  change JointFeasible tail head C x at hx
  refine ⟨fun e _ => ⟨hx.pnonneg e, ?_⟩, fun i _ v _ => hx.wmem i v⟩
  by_cases hh : Reach tail head (head e)
  · have hn : ¬ IsTerm tail (tail e) := fun h => h e rfl
    rw [← hx.psum (tail e) hn (reach_tail hh)]
    exact Finset.single_le_sum (f := x.1) (fun e _ => hx.pnonneg e)
      (mem_filter.2 ⟨mem_univ _, rfl⟩)
  · rw [hx.plive e hh]
    exact zero_le_one

#print axioms jointDomain_convex
#print axioms jointDomain_compact
end TerminatingNash
open Finset

namespace TerminatingNash
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem jointDomain_nonempty (tail head : E → V) (C : ℝ) (hC : 0 ≤ C) :
    (jointDomain tail head C).Nonempty := by
  classical
  have he (v : V) (hv : ¬ IsTerm tail v ∧ Reach tail head v) :
      ∃ e, tail e = v ∧ Reach tail head (head e) := by
    obtain ⟨l, hl⟩ := hv.2
    cases hl with
    | nil ht => exact (hv.1 ht).elim
    | @cons e l h => exact ⟨e, rfl, h.reach⟩
  let b (v : V) (hv : ¬ IsTerm tail v ∧ Reach tail head v) : E :=
    Classical.choose (he v hv)
  have hb (v : V) (hv : ¬ IsTerm tail v ∧ Reach tail head v) :
      tail (b v hv) = v ∧ Reach tail head (head (b v hv)) := Classical.choose_spec (he v hv)
  let p (e : E) : ℝ := if h : ¬ IsTerm tail (tail e) ∧ Reach tail head (tail e) then
      if e = b (tail e) h then 1 else 0
    else 0
  refine ⟨(p, fun _ _ => 0), ⟨fun _ _ _ => rfl, ?_, ?_, ?_, fun _ _ => ⟨le_rfl, hC⟩⟩⟩
  · intro e
    dsimp [p]
    split_ifs <;> norm_num
  · intro e hdead
    dsimp [p]
    split_ifs with hv hb'
    · exact (hdead (hb' ▸ (hb (tail e) hv).2)).elim
    · rfl
    · rfl
  · intro v ht hr
    let e₀ := b v ⟨ht,hr⟩
    have he₀ : e₀ ∈ outArcs tail v :=
      mem_filter.2 ⟨mem_univ _, (hb v ⟨ht,hr⟩).1⟩
    change (∑ e ∈ outArcs tail v, p e) = (1 : ℝ)
    calc
      (∑ e ∈ outArcs tail v, p e) =
          (∑ e ∈ outArcs tail v, if e = e₀ then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro e he'
        have htail := (mem_filter.1 he').2
        simp [p, htail, ht, hr, e₀]
      _ = 1 := by simp [he₀]

/-- Lean v4.32.1's precise remaining input, available as
`brouwer_fixed_point` in harfe/fixed-point-theorems-lean4 (v4.35.0). -/
def BrouwerOnDiscAmbient (V E : Type*) [Fintype V] [Fintype E] : Prop :=
  ∀ (s : Set (DiscAmbient V E)), Convex ℝ s → IsCompact s → s.Nonempty →
    ∀ (f : C(s,s)), ∃ x, f x = x

theorem discEq_of_brouwer
    {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
    (brouwer : BrouwerOnDiscAmbient V E) (pos : ∀ i e, 0 < c i e)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ p W, DiscEq tail head owner c γ p W := by
  obtain ⟨D, hD, hDb⟩ := exists_cost_bound pos
  let C := D / (1 - γ)
  have hc : 0 ≤ C := div_nonneg hD (by linarith)
  have hDC : C * (1 - γ) = D := div_mul_cancel₀ _ (by linarith)
  have hcost (i : Fin 2) (e : E) : 0 ≤ c i e ∧ c i e + γ * C ≤ C := by
    refine ⟨(pos i e).le, ?_⟩
    nlinarith [hDb i e]
  let K := jointDomain tail head C
  let f : C(K,K) := ⟨fun x => ⟨jointStep tail head owner c γ x.val,
      jointStep_feasible x.property hc hγ0.le hcost⟩,
    ((continuous_jointStep tail head owner c γ).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer K (jointDomain_convex tail head C)
    (jointDomain_compact tail head C) (jointDomain_nonempty tail head C hc) f
  exact ⟨x.val.1, x.val.2, discEq_of_jointStep_fixed x.property (congrArg Subtype.val hx)⟩

theorem main_of_brouwer [Nonempty E]
    {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
    (brouwer : BrouwerOnDiscAmbient V E) (pos : ∀ i e, 0 < c i e)
    (s : V) (hs : Reach tail head s) : ∃ σ, IsTerminalNE tail head owner c s σ :=
  main pos (discEq_of_brouwer brouwer pos) s hs

#print axioms jointDomain_nonempty
#print axioms discEq_of_brouwer
#print axioms main_of_brouwer
end TerminatingNash
