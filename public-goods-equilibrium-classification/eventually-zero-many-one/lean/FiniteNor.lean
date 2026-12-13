import FiniteNorGraph
import FiniteArithmetic

namespace FiniteZeroGoods
open CofiniteGoods
open scoped Classical BigOperators
variable {V C : Type*} [Fintype V] [Fintype C]

theorem spaced_module_on_graph (Pos Neg : C → V → Prop) (T : ℕ → Bool)
    (Q d P : ℕ) (hd : 3≤d) (h0 : T 0=true) (h1 : T 1=false) (h2 : T 2=false) (hD : T d=true)
    (x : NorCoreV V C (d-1) P → Bool)
    (hx : WeightedEq (norCore Pos Neg (d-1) P) (norWeights Q) T x) (c : C) :
    x (.inl (clause c sRole))=false ∧ x (.inl (clause c tRole))=true ∧ x (.inr c)=false ∧
    ∀ j, x (.inl (clause c (leafRole j)))=false := by
  let s := x (.inl (clause c sRole))
  let t := x (.inl (clause c tRole))
  let n := x (.inr c)
  let a := T (bit t)
  have hN : n=T (bit s+bit t) := by
    have he := hx (.inr c)
    rwa [nor_count] at he
  have hL (j : Fin (d-1)) : x (.inl (clause c (leafRole j)))=a := by
    have he := hx (.inl (clause c (leafRole j)))
    rw [nor_old_count,nor_contribution_leaf,local_leaf_count,add_zero] at he
    change _ = T (bonus t 1) at he
    have he' : bonus t 1=bit t := by cases t <;> rfl
    rw [he'] at he
    exact he
  have hPhase : phaseCount (fun j : Fin (d-1) => x (.inl (clause c (leafRole j)))) =
      bonus a (d-1) := by
    simp only [phaseCount,hL]
    cases a <;> simp [bonus,bit]
  have hT : t=T (bit s+bit n+bonus a (d-1)) := by
    have he := hx (.inl (clause c tRole))
    rw [nor_old_count,nor_contribution_t,t_count,hPhase] at he
    change t = T (bonus s 1+bonus a (d-1)+bit n) at he
    have hB : bonus s 1=bit s := by cases s <;> rfl
    rwa [hB,add_right_comm] at he
  obtain ⟨hs,ht,hn,ha⟩ := (spaced_neutral_module T d hd h0 h1 h2 hD s t n a).mp ⟨hN,rfl,hT⟩
  exact ⟨hs,ht,hn,fun j => (hL j).trans ha⟩

theorem spaced_weighted_iff (Pos Neg : C → V → Prop) (T : ℕ → Bool) (Q d r : ℕ)
    (hd : 3≤d) (hdr : d≤r) (hQ : r<Q)
    (h : EventuallyZeroTop T r) (h1 : T 1=false) (h2 : T 2=false) (hD : T d=true) :
    (∃ x, WeightedEq (norCore Pos Neg (d-1) (r-1)) (norWeights Q) T x) ↔
      ∃ y, SatisfiesCNF Pos Neg y := by
  have hCore := weighted_forced_cnf_iff Pos Neg T 1 Q (d-1) r (by decide) (by omega) hQ h h1
  constructor
  · rintro ⟨x,hx⟩
    have hF (c : C) := spaced_module_on_graph Pos Neg T Q d (r-1) hd h.leading_one h1 h2 hD x hx c
    have hProj := nor_project Pos Neg T Q (d-1) (r-1) x (fun c => (hF c).2.2.1) hx
    refine hCore.mp ⟨fun u => x (.inl u),hProj,fun c => ?_⟩
    refine ⟨(hF c).1,(hF c).2.1,(hF c).2.2.2,fun j => ?_⟩
    have he := hProj (clause c (fixedRole j))
    rw [local_fixed_count,(hF c).1] at he
    exact he.trans h.leading_one
  · intro ht
    obtain ⟨x,hx,hF⟩ := hCore.mpr ht
    exact ⟨extendNor x,nor_extend Pos Neg T Q (d-1) (r-1) x hx hF h1⟩

theorem spaced_actual_cnf_iff [Nonempty C] (Pos Neg : C → V → Prop) (T : ℕ → Bool)
    (Q d r : ℕ) (hd : 3≤d) (hdr : d≤r) (hQ : r<Q)
    (h : EventuallyZeroTop T r) (h1 : T 1=false) (h2 : T 2=false) (hD : T d=true) :
    (∃ x, Equilibrium (variableBlowup (norCore Pos Neg (d-1) (r-1)) (norWeights Q)) T x ∧ Nontrivial x) ↔
      ∃ y, SatisfiesCNF Pos Neg y := by
  have hFlip := spaced_weighted_iff Pos Neg T Q d r hd hdr hQ h h1 h2 hD
  rw [variableBlowup_correspondence _ _ _ (norWeights_pos Q (by omega))]
  constructor
  · rintro ⟨x,hx,_⟩
    exact hFlip.mp ⟨x,hx⟩
  · intro hy
    obtain ⟨x,hx⟩ := hFlip.mpr hy
    obtain ⟨c⟩ := ‹Nonempty C›
    have he := spaced_module_on_graph Pos Neg T Q d (r-1) hd h.leading_one h1 h2 hD x hx c
    exact ⟨x,hx,⟨.inl (clause c tRole),he.2.1⟩⟩

theorem closed_spacing_at_least_three_realizes_CNF [Nonempty C] (Pos Neg : C → V → Prop)
    (T : ℕ → Bool) (r : ℕ) (h : EventuallyZeroTop T r) (hr : 0<r)
    (hClosed : OnesDifferenceClosed T) (h1 : T 1=false) (h2 : T 2=false) :
    ∃ d≥3, d≤r ∧
      ((∃ x, Equilibrium (variableBlowup (norCore Pos Neg (d-1) (r-1)) (norWeights (r+1))) T x ∧
        Nontrivial x) ↔ ∃ y, SatisfiesCNF Pos Neg y) := by
  obtain ⟨d,hd,hdr,hSupp⟩ := closed_top_arithmetic T r h hClosed hr
  have hD : T d=true := (hSupp d).mpr ⟨hdr,dvd_refl d⟩
  have hD3 : 3≤d := by
    by_contra hn
    have hSmall : d=1 ∨ d=2 := by omega
    rcases hSmall with (rfl|rfl)
    · rw [h1] at hD; contradiction
    · rw [h2] at hD; contradiction
  exact ⟨d,hD3,hdr,spaced_actual_cnf_iff Pos Neg T (r+1) d r hD3 hdr (by omega) h h1 h2 hD⟩

end FiniteZeroGoods
#print axioms FiniteZeroGoods.spaced_actual_cnf_iff
#print axioms FiniteZeroGoods.closed_spacing_at_least_three_realizes_CNF
