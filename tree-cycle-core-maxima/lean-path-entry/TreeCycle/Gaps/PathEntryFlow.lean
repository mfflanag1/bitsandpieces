import TreeCycle.Gaps.PathEntryLayered
import TreeCycle.Gaps.PathEntryMatching

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
variable {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}

abbrev Network (S : Finset (Fin n × J)) := Fin (Fintype.card J + 1) ⊕ S

def networkLayers (S : Finset (Fin n × J)) : Layered (Network S) n where
  layer := Sum.elim (fun _ => 0) (fun x => x.val.1.val + 1)
  bound := by
    rintro (d|x)
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt x.val.1.isLt

private theorem enoughDummies (S : Finset (Fin n × J)) :
    Fintype.card {u : Network S // (networkLayers S).layer u = 1} <
      Fintype.card {u : Network S // (networkLayers S).layer u = 0} := by
  let enc : {u : Network S // (networkLayers S).layer u = 1} → J :=
    fun u => match h : u.val with
    | Sum.inl _ => False.elim (by have hL := u.property; rw [h] at hL; simp [networkLayers] at hL)
    | Sum.inr x => x.val.2
  have he : Function.Injective enc := by
    rintro ⟨u, hu⟩ ⟨v,hv⟩ eq
    rcases u with u|u <;> rcases v with v|v <;> simp [networkLayers, enc] at hu hv eq
    apply Subtype.ext
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext (by omega)) eq))
  let dec : Fin (Fintype.card J+1) → {u : Network S // (networkLayers S).layer u = 0} :=
    fun d => ⟨Sum.inl d, rfl⟩
  have hd : Function.Injective dec := fun a b e => Sum.inl.inj (congrArg Subtype.val e)
  have h1 := Fintype.card_le_of_injective enc he
  have h0 := Fintype.card_le_of_injective dec hd
  rw [Fintype.card_fin] at h0
  omega

abbrev CoalitionTeam (S : Finset (Fin n × J)) :=
  {t : Fin n → J // ∀ i, (i,t i) ∈ S}

private theorem findReal (S : Finset (Fin n × J)) (u : Network S) (i : Fin n)
    (h : (networkLayers S).layer u = i.val+1) :
    ∃ j : J, ∃ hj : (i,j) ∈ S, u = Sum.inr ⟨(i,j), hj⟩ := by
  rcases u with d|x
  · change 0 = i.val+1 at h
    omega
  · have hi : x.val.1 = i := Fin.ext (Nat.add_right_cancel h)
    exact ⟨x.val.2, by rw [← hi]; exact x.property, congrArg Sum.inr (Subtype.ext (Prod.ext hi rfl))⟩

noncomputable def encodeTeam (S : Finset (Fin n × J)) (t : CoalitionTeam S) :
    LayerTeam (networkLayers S) :=
  ⟨fun i => Sum.inr ⟨(i,t.val i), t.property i⟩, fun _ => rfl⟩

private theorem encodeTeam_injective (S : Finset (Fin n × J)) :
    Function.Injective (encodeTeam S) := by
  intro t u eq
  apply Subtype.ext
  funext i
  have eq' := congrArg (fun t : LayerTeam (networkLayers S) => t.val i) eq
  exact congrArg (fun x : S => x.val.2) (Sum.inr.inj eq')

private theorem encodeTeam_surjective (S : Finset (Fin n × J)) :
    Function.Surjective (encodeTeam S) := by
  intro t
  choose j hj hl using fun i => findReal S (t.val i) i (t.property i)
  exact ⟨⟨j,hj⟩, Subtype.ext (funext (fun i => (hl i).symm))⟩

noncomputable def teamEquiv (S : Finset (Fin n × J)) :
    CoalitionTeam S ≃ LayerTeam (networkLayers S) :=
  Equiv.ofBijective (encodeTeam S) ⟨encodeTeam_injective S, encodeTeam_surjective S⟩

/-- Signed real team worth: player weights and adjacent pair weights. -/
def pathScore (B : (Fin n × J) → (Fin n × J) → ℝ) (ω : (Fin n × J) → ℝ)
    (t : Fin n → J) : ℝ :=
  ∑ i, (ω (i,t i) + if h : i.val+1 < n then
    B (i,t i) (⟨i.val+1,h⟩, t ⟨i.val+1,h⟩) else 0)

def arcMatrix (S : Finset (Fin n × J)) (B : (Fin n × J) → (Fin n × J) → ℝ)
    (ω : Fin n × J → ℝ) : Network S → Network S → ℝ
  | Sum.inl _, _ => 0
  | Sum.inr u, Sum.inl _ => ω u.val
  | Sum.inr u, Sum.inr v => if u = v then 0 else ω u.val + B u.val v.val

private theorem arc_diag (S : Finset (Fin n × J))
    (B : (Fin n × J) → (Fin n × J) → ℝ) (ω : Fin n × J → ℝ) :
    ∀ u, arcMatrix S B ω u u = 0 := by rintro (u|u) <;> simp [arcMatrix]

private theorem arc_dummy (S : Finset (Fin n × J))
    (B : (Fin n × J) → (Fin n × J) → ℝ) (ω : Fin n × J → ℝ) :
    dummyInvariant (networkLayers S) (arcMatrix S B ω) := by
  constructor
  · rintro (u|u) v hu <;> simp [networkLayers, arcMatrix] at *
  · rintro (u|u) (v|v) (w|w) hv hw <;> simp [networkLayers, arcMatrix] at *

private theorem encodeTeam_score (S : Finset (Fin n × J))
    (B : (Fin n × J) → (Fin n × J) → ℝ) (ω : Fin n × J → ℝ) (e : Network S)
    (he : (networkLayers S).layer e = 0) (t : CoalitionTeam S) :
    teamCycleWeight (networkLayers S) (arcMatrix S B ω) e (encodeTeam S t) =
      pathScore B ω t.val := by
  rcases e with e|e
  · unfold teamCycleWeight pathScore
    rw [Fin.sum_univ_succ]
    change 0 + _ = _
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val+1 < n
    · have hr : finRotate (n+1) i.succ = (⟨i.val+1,hi⟩ : Fin n).succ := finRotate_of_lt hi
      rw [hr, dif_pos hi]
      change (if (⟨(i,t.val i), t.property i⟩ : S) =
          ⟨(⟨i.val+1,hi⟩,t.val ⟨i.val+1,hi⟩), t.property ⟨i.val+1,hi⟩⟩ then _ else _) = _
      rw [if_neg]
      intro h
      have eq := congrArg (fun x : S => x.val.1.val) h
      change i.val = i.val+1 at eq
      omega
    · rw [dif_neg hi, add_zero]
      have hs : i.succ = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      rw [show finRotate (n+1) i.succ = 0 by rw [hs, finRotate_last]]
      rfl
  · simp [networkLayers] at he

private theorem cardPlayers_sum (S : Finset (Fin n × J)) (p : Network S → ℝ) :
    (∑ u ∈ activePlayers (networkLayers S), p u) = ∑ x : S, p (Sum.inr x) := by
  classical
  have eq : activePlayers (networkLayers S) =
      (Finset.univ : Finset S).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext u
    rcases u with d|x <;> simp [activePlayers, networkLayers]
  rw [eq, Finset.sum_map]
  rfl

private theorem gmembers_subset_iff (S : Finset (Fin n × J)) (t : Fin n → J) :
    gmembers t ⊆ S ↔ ∀ i, (i,t i) ∈ S := by
  constructor
  · intro h i
    exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · intro h x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact h i

/-- The signed flow lemma on actual TreeCycle coalition matchings, for
arbitrary unequal or empty sectors and arbitrary real scores. -/
theorem exists_signed_path_cover (hn : 0 < n) (S : Finset (Fin n × J))
    (B : (Fin n × J) → (Fin n × J) → ℝ) (ω : Fin n × J → ℝ) :
    ∃ (p : Fin n × J → ℝ) (P : Finset (Fin n → J)), P ∈ gmatchingsIn S ∧
      (∀ x, 0 ≤ p x) ∧ (∀ x, x ∉ S → p x = 0) ∧
      (∀ t, gmembers t ⊆ S → pathScore B ω t ≤ gpay p t) ∧
      (∑ x ∈ S, p x) = ∑ t ∈ P, pathScore B ω t := by
  classical
  obtain ⟨e,f,Q,he,hf,hQ,hcover,hsum⟩ := signed_layered_payoff
    (networkLayers S) (arcMatrix S B ω) (arc_dummy S B ω) (arc_diag S B ω)
    hn (enoughDummies S)
  let p : Fin n × J → ℝ := fun x => if hx : x ∈ S then f (Sum.inr ⟨x,hx⟩) else 0
  let decode : LayerTeam (networkLayers S) → (Fin n → J) := fun t => ((teamEquiv S).symm t).val
  have dec_inj : Function.Injective decode :=
    fun u v h => (teamEquiv S).symm.injective (Subtype.ext h)
  have dec_ok (t : LayerTeam (networkLayers S)) : gmembers (decode t) ⊆ S :=
    (gmembers_subset_iff S _).mpr ((teamEquiv S).symm t).property
  have score (t : LayerTeam (networkLayers S)) :
      teamCycleWeight (networkLayers S) (arcMatrix S B ω) e t = pathScore B ω (decode t) := by
    have h := encodeTeam_score S B ω e he ((teamEquiv S).symm t)
    change teamCycleWeight (networkLayers S) (arcMatrix S B ω) e
      (teamEquiv S ((teamEquiv S).symm t)) = _ at h
    rwa [Equiv.apply_symm_apply] at h
  refine ⟨p, Q.image decode, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · intro t ht u hu htu i eq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      have hne : a ≠ b := fun h => htu (congrArg decode h)
      apply hQ a ha b hb hne i
      have eqA : encodeTeam S ((teamEquiv S).symm a) = a := (teamEquiv S).apply_symm_apply a
      have eqB : encodeTeam S ((teamEquiv S).symm b) = b := (teamEquiv S).apply_symm_apply b
      rw [← eqA, ← eqB]
      exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl eq))
    · intro t ht
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
      exact dec_ok a
  · intro x
    dsimp [p]
    split <;> simp [hf]
  · intro x hx
    exact dif_neg hx
  · intro t ht
    let a : CoalitionTeam S := ⟨t, (gmembers_subset_iff S t).mp ht⟩
    have hd := hcover (encodeTeam S a)
    rw [encodeTeam_score S B ω e he a] at hd
    change pathScore B ω t ≤ ∑ i, p (i,t i)
    refine hd.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
    change f (Sum.inr (⟨(i,t i), a.property i⟩ : S)) = p (i,t i)
    dsimp only [p]
    rw [dif_pos (a.property i)]
  · rw [Finset.sum_image dec_inj.injOn]
    conv_rhs => simp only [← score, ← hsum, cardPlayers_sum]
    rw [← Finset.sum_attach S p]
    exact Finset.sum_congr rfl (fun x _ => dif_pos x.property)

end TriMarket.Gaps.PathEntry

#print axioms TriMarket.Gaps.PathEntry.exists_signed_path_cover
