import BaseGirth
import LastZero

namespace CofiniteGoods
open scoped Classical
universe u v
variable {C : Type u} {A : Type v} [Fintype C] [Fintype A] [Nonempty C]

theorem last_zero_at_or_above (T : ℕ → Bool)
    (hTail : ∃ M, ∀ n≥M, T n=true) {j : ℕ} (hj : T j=false) :
    ∃ z, j≤z ∧ T z=false ∧ ∀ n>z, T n=true := by
  classical
  obtain ⟨M,hM⟩ := hTail
  have hBound (n : ℕ) (hn : T n=false) : n≤M := by
    by_contra he
    rw [hM n (by omega)] at hn
    contradiction
  let z := Nat.findGreatest (fun n => T n=false) M
  refine ⟨z,Nat.le_findGreatest (hBound j hj) hj,Nat.findGreatest_spec (P := fun n => T n=false) (hBound j hj) hj,?_⟩
  intro n hn
  by_contra he
  have hFalse : T n=false := Bool.eq_false_iff.mpr he
  have hLe := Nat.le_findGreatest (P := fun n => T n=false) (hBound n hFalse) hFalse
  change n≤z at hLe
  omega

/-- An actual finite simple graph realizes the exact positive-one-in-three
instance under any eventually-one pattern with a one before a zero.
The theorem is a mathematical iff, not an encoded polynomial-time reduction. -/
theorem eventually_one_nonmonotone_realizes_SAT (formula : C → Fin 3 → A) (T : ℕ → Bool)
    (hTail : ∃ M, ∀ n≥M, T n=true) (hInversion : ∃ s j, s<j ∧ T s=true ∧ T j=false) :
    ∃ (V : Type (max u v)) (fV : Fintype V) (G : SimpleGraph V),
      ((∃ x, @Equilibrium V fV G T x ∧ Nontrivial x) ↔ ∃ value, SatisfiesExactOne formula value) := by
  classical
  obtain ⟨s,j,hsj,hs,hj⟩ := hInversion
  obtain ⟨z,hjz,hz,hTail'⟩ := last_zero_at_or_above T hTail hj
  have hsz : s<z := by omega
  cases h0 : T 0 with
  | true =>
    let G := reductionGraph formula 3 (by decide)
    let G' := variableBlowup G (fun _ => z)
    refine ⟨_,inferInstance,G',?_⟩
    exact (last_zero_nontrivial_equivalence G T z (by omega) h0 hz hTail').trans
      (reduction_graph_nontrivial_iff formula 3 (by decide) basePattern (fun _ _ => rfl))
  | false =>
    have hs0 : 0<s := by
      by_contra h
      have he : s=0 := by omega
      rw [he,h0] at hs
      contradiction
    cases ha : T (z-s) with
    | true =>
      let G := reductionGraph formula 3 (by decide)
      let G' := variableBlowup (guardGraph G) (guardWeights (z-s) s (z+1))
      have c : C := Classical.choice ‹Nonempty C›
      have hNe : (Sum.inl (Sum.inr (c,0)) : CoreV C (TrackPadding formula 3) ⊕
          PinKeys C (TrackPadding formula 3) × PinV 3) ≠ Sum.inl (Sum.inr (c,1)) := by
        intro he
        have h : (0:Fin 5) = 1 := (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj he))).2
        contradiction
      letI : _root_.Nontrivial (CoreV C (TrackPadding formula 3) ⊕ PinKeys C (TrackPadding formula 3) × PinV 3) :=
        ⟨⟨_,_,hNe⟩⟩
      refine ⟨_,inferInstance,G',?_⟩
      exact (last_zero_guard_bank G T s z hs0 hsz hs ha hz hTail'
        (reduction_graph_max_degree formula 3 (by decide))).trans
        (reduction_graph_nontrivial_iff formula 3 (by decide) basePattern (fun _ _ => rfl))
    | false =>
      let g := z+1
      have hg : 3≤g := by change 3≤z+1; omega
      let G := reductionGraph formula g hg
      let G' := variableBlowup (switchGraph (copies G (Fin (z+1)))) (switchWeights (z-s) s)
      letI : Nonempty (CoreV C (TrackPadding formula g) ⊕ PinKeys C (TrackPadding formula g) × PinV g) :=
        ⟨.inl (.inr (Classical.choice ‹Nonempty C›,0))⟩
      have hgap : z < (z-s)*g := by
        have h : g≤(z-s)*g := Nat.le_mul_of_pos_left g (by omega)
        change z+1≤_ at h
        omega
      refine ⟨_,inferInstance,G',?_⟩
      exact (last_zero_shared_switch G T s z g hs0 hsz h0 hs ha hz hTail'
        (reduction_graph_girth formula g hg) hgap (reduction_graph_max_degree formula g hg)).trans
        (reduction_graph_nontrivial_iff formula g hg basePattern (fun _ _ => rfl))

end CofiniteGoods
#print axioms CofiniteGoods.eventually_one_nonmonotone_realizes_SAT
