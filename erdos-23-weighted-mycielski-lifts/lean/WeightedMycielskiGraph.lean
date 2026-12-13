import WeightedMycielskiCuts

open scoped BigOperators
namespace WeightedMycielski
noncomputable section

variable {V : Type*} [Fintype V]

def graphMatrix (A : V → V → Bool) (w : V → ℝ) (i j : V) : ℝ :=
  if A i j then w i*w j else 0

def degreeMass (A : V → V → Bool) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, if A i j then w j else 0

def TriangleFree (A : V → V → Bool) : Prop :=
  ∀ i j k, A i j = true → A i k = true → A j k ≠ true

theorem degreeMass_pair_le (A : V → V → Bool) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hA : TriangleFree A) (i j : V) (hij : A i j = true) :
    degreeMass A w i + degreeMass A w j ≤ total w := by
  unfold degreeMass total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  cases hi : A i k <;> cases hj : A j k <;> simp [hw]
  exact (hA i j k hij hi hj).elim

theorem matrix_row (A : V → V → Bool) (w : V → ℝ) (i : V) :
    (∑ j, graphMatrix A w i j) = w i * degreeMass A w i := by
  unfold degreeMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : A i j <;> simp [graphMatrix,h]

theorem matrix_mul_degree (A : V → V → Bool) (w : V → ℝ) :
    (∑ i, ∑ j, graphMatrix A w i j * degreeMass A w i) =
      ∑ i, w i*(degreeMass A w i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,matrix_row]
  ring

omit [Fintype V] in
theorem matrix_symm (A : V → V → Bool) (w : V → ℝ) (hA : ∀ i j, A i j = A j i)
    (i j : V) : graphMatrix A w i j = graphMatrix A w j i := by
  unfold graphMatrix
  rw [hA i j,mul_comm]

theorem weighted_mantel (A : V → V → Bool) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j, A i j = A j i) (ht : TriangleFree A) :
    edgeTotal (graphMatrix A w) ≤ (total w)^2/2 := by
  let M := graphMatrix A w
  let d := degreeMass A w
  let S := ∑ i, w i*(d i)^2
  let E := edgeTotal M
  let W := total w
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  have hsum : (∑ i, w i*d i) = E := by
    unfold E edgeTotal
    exact (Finset.sum_congr rfl (fun i _ => matrix_row A w i)).symm
  have hquad : E^2 ≤ W*S := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*d i)
    have hr (i : V) : Real.sqrt (w i)*(Real.sqrt (w i)*d i) = w i*d i := by
      rw [← mul_assoc,← pow_two,Real.sq_sqrt (hw i)]
    simpa only [hr,hsum,Real.sq_sqrt (hw _),mul_pow,W,total,S] using h
  have hhalf : (∑ i, ∑ j, M i j * d j) = S := by
    rw [Finset.sum_comm]
    have h : (∑ i, ∑ j, M j i * d i) = ∑ i, ∑ j, M i j * d i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change graphMatrix A w j i * d i = graphMatrix A w i j * d i
      rw [matrix_symm A w hs j i]
    rw [h]
    exact matrix_mul_degree A w
  have h2 : 2*S ≤ W*E := by
    have h : (∑ i, ∑ j, M i j*(d i+d j)) ≤ ∑ i, ∑ j, M i j*W := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : A i j = true
      · have hM : 0 ≤ M i j := by simp [M,graphMatrix,h,mul_nonneg (hw i) (hw j)]
        exact mul_le_mul_of_nonneg_left (degreeMass_pair_le A w hw ht i j h) hM
      · simp [M,graphMatrix,h]
    have hright : (∑ i, ∑ j, M i j*W) = E*W := by
      simp only [← Finset.sum_mul,E,edgeTotal]
    simp only [mul_add,Finset.sum_add_distrib,hright] at h
    change (∑ i, ∑ j, M i j*d i) + (∑ i, ∑ j, M i j*d j) ≤ E*W at h
    have hf : (∑ i, ∑ j, M i j*d i) = S := matrix_mul_degree A w
    rw [hf,hhalf] at h
    linarith
  have hg := mul_le_mul_of_nonneg_left h2 hW
  have he2 : E*E*2 ≤ W^2*E := by nlinarith
  change E ≤ W^2/2
  by_cases he : E ≤ 0
  · nlinarith [sq_nonneg W]
  · have hp : 0 < E := lt_of_not_ge he
    have hh : E*(2*E) ≤ E*(W^2) := by nlinarith
    have := le_of_mul_le_mul_left hh hp
    linarith

def liftAdjacency (A : V → V → Bool) : Lift V → Lift V → Bool
  | none, none => false
  | none, some (b,_) => b
  | some (b,_), none => b
  | some (b,v), some (c,u) => if b && c then false else A v u

omit [Fintype V] in
theorem liftMatrix_graph (A : V → V → Bool) (w : V → ℝ) (a : ℝ) :
    liftMatrix (graphMatrix A w) w a =
      graphMatrix (liftAdjacency A) (liftWeight w a) := by
  funext i j
  rcases i with _ | ⟨b,i⟩ <;> rcases j with _ | ⟨c,j⟩
  · simp [liftMatrix,graphMatrix,liftAdjacency]
  · cases c <;> simp [liftMatrix,graphMatrix,liftAdjacency,liftWeight]
  · cases b <;> simp [liftMatrix,graphMatrix,liftAdjacency,liftWeight,mul_comm]
  · cases b <;> cases c <;> simp [liftMatrix,graphMatrix,liftAdjacency,liftWeight]

theorem triangleFree_double_cut (A : V → V → Bool) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, A i j = A j i) (ht : TriangleFree A)
    (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) (hW : 0 < total w)
    (c : V → Bool) (hc : defect (graphMatrix A w) c ≤ (total w)^2/25) :
    ∃ c' : Lift (Lift V) → Bool,
      defect (graphMatrix (liftAdjacency (liftAdjacency A)) (liftWeight (liftWeight w u) r)) c' ≤
        (999/25000:ℝ)*total (liftWeight (liftWeight w u) r)^2 := by
  obtain ⟨b,hb⟩ := scaled_double_lift_cut (graphMatrix A w) w u r hu hr hW
    (weighted_mantel A w hw hs ht) c hc
  rw [liftMatrix_graph,liftMatrix_graph] at hb
  exact ⟨b,hb⟩


omit [Fintype V] in
theorem liftWeight_nonneg (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) :
    ∀ i, 0 ≤ liftWeight w a i := by
  intro i
  rcases i with _ | ⟨b,j⟩
  · exact ha
  · exact hw j

theorem defect_perturb_delete (A A' : V → V → Bool) (w w' : V → ℝ)
    (hsub : ∀ i j, A' i j = true → A i j = true)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hup : ∀ i, w' i ≤ (1+1/10000)*w i) (c : V → Bool) :
    defect (graphMatrix A' w') c ≤ defect (graphMatrix A w) c * (1+1/10000)^2 := by
  let k : ℝ := 1+1/10000
  have hk : 0 ≤ k := by unfold k; positivity
  have hp (i j : V) : w' i*w' j ≤ k^2*(w i*w j) := by
    have h := mul_le_mul (hup i) (hup j) (hw' j) (mul_nonneg hk (hw i))
    exact h.trans_eq (by change k*w i*(k*w j) = _; ring)
  have h : cross (graphMatrix A' w') c c ≤ k^2 * cross (graphMatrix A w) c c := by
    unfold cross
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hsame : c i = c j
    · by_cases h : A' i j = true
      · simp [hsame,graphMatrix,h,hsub i j h,hp]
      · have hn : 0 ≤ graphMatrix A w i j := by
          unfold graphMatrix
          split <;> simp [mul_nonneg (hw i) (hw j)]
        have hzero : graphMatrix A' w' i j = 0 := by simp [graphMatrix,h]
        simpa only [hsame,if_true,hzero] using mul_nonneg (sq_nonneg k) hn
    · simp [hsame]
  unfold defect
  change cross (graphMatrix A' w') c c / 2 ≤ cross (graphMatrix A w) c c / 2 * k^2
  have hh := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
  exact hh.trans_eq (by ring)

theorem total_perturb_lower (w w' : V → ℝ) (hdown : ∀ i, (1-1/10000)*w i ≤ w' i) :
    total w * (1-1/10000) ≤ total w' := by
  unfold total
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => by simpa [mul_comm] using hdown i)

theorem sharp_after_double_perturb_delete (A : V → V → Bool) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, A i j = A j i) (ht : TriangleFree A)
    (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) (hW : 0 < total w)
    (c : V → Bool) (hc : defect (graphMatrix A w) c ≤ (total w)^2/25)
    (A' : Lift (Lift V) → Lift (Lift V) → Bool) (w' : Lift (Lift V) → ℝ)
    (hsub : ∀ i j, A' i j = true → liftAdjacency (liftAdjacency A) i j = true)
    (hdown : ∀ i, (1-1/10000)*liftWeight (liftWeight w u) r i ≤ w' i)
    (hup : ∀ i, w' i ≤ (1+1/10000)*liftWeight (liftWeight w u) r i) :
    ∃ c', defect (graphMatrix A' w') c' ≤ (total w')^2 / 25 := by
  obtain ⟨b,hb⟩ := triangleFree_double_cut A w hw hs ht u r hu hr hW c hc
  let W := liftWeight (liftWeight w u) r
  let G := liftAdjacency (liftAdjacency A)
  have hnon : ∀ i, 0 ≤ W i := liftWeight_nonneg _ (liftWeight_nonneg w hw u hu) r hr
  have hn' (i : Lift (Lift V)) : 0 ≤ w' i :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1-1/10000) (hnon i)).trans (hdown i)
  have hN : 0 ≤ total W := Finset.sum_nonneg (fun i _ => hnon i)
  refine ⟨b,robust_slack (total W) (total w') (defect (graphMatrix G W) b)
    (defect (graphMatrix A' w') b) hN (total_perturb_lower W w' hdown) hb ?_⟩
  exact defect_perturb_delete G A' W w' hsub hnon hn' hup b


omit [Fintype V] in
theorem liftAdjacency_symm (A : V → V → Bool) (hs : ∀ i j, A i j = A j i) :
    ∀ i j, liftAdjacency A i j = liftAdjacency A j i := by
  intro i j
  rcases i with _ | ⟨b,i⟩ <;> rcases j with _ | ⟨c,j⟩
  · rfl
  · rfl
  · rfl
  · simp [liftAdjacency, Bool.and_comm, hs i j]

omit [Fintype V] in
theorem liftAdjacency_triangleFree (A : V → V → Bool) (ht : TriangleFree A) :
    TriangleFree (liftAdjacency A) := by
  intro i j k
  rcases i with _ | ⟨a,i⟩ <;> rcases j with _ | ⟨b,j⟩ <;> rcases k with _ | ⟨c,k⟩
  all_goals try cases a
  all_goals try cases b
  all_goals try cases c
  all_goals simp [liftAdjacency]
  all_goals intro a b; simpa using ht i j k a b

def candidateDefects (M : V → V → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (defect M)

theorem candidateDefects_nonempty (M : V → V → ℝ) : (candidateDefects M).Nonempty := by
  classical
  unfold candidateDefects
  exact ⟨defect M (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def beta (M : V → V → ℝ) : ℝ :=
  (candidateDefects M).min' (candidateDefects_nonempty M)

theorem exists_eq_beta (M : V → V → ℝ) : ∃ c, defect M c = beta M := by
  classical
  have h := Finset.min'_mem _ (candidateDefects_nonempty M)
  unfold candidateDefects at h
  obtain ⟨c,_,hc⟩ := Finset.mem_image.1 h
  exact ⟨c,hc⟩

theorem beta_le_defect (M : V → V → ℝ) (c : V → Bool) : beta M ≤ defect M c := by
  classical
  unfold beta candidateDefects
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem triangleFree_double_beta (A : V → V → Bool) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, A i j = A j i) (ht : TriangleFree A)
    (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) (hW : 0 < total w)
    (hc : beta (graphMatrix A w) ≤ (total w)^2/25) :
    beta (graphMatrix (liftAdjacency (liftAdjacency A)) (liftWeight (liftWeight w u) r)) ≤
      (999/25000:ℝ)*total (liftWeight (liftWeight w u) r)^2 := by
  obtain ⟨c,he⟩ := exists_eq_beta (graphMatrix A w)
  obtain ⟨c',hh⟩ := triangleFree_double_cut A w hw hs ht u r hu hr hW c (he ▸ hc)
  exact (beta_le_defect _ c').trans hh

theorem robust_triangleFree_double_beta (A : V → V → Bool) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, A i j = A j i) (ht : TriangleFree A)
    (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) (hW : 0 < total w)
    (hc : beta (graphMatrix A w) ≤ (total w)^2/25)
    (A' : Lift (Lift V) → Lift (Lift V) → Bool) (w' : Lift (Lift V) → ℝ)
    (hsub : ∀ i j, A' i j = true → liftAdjacency (liftAdjacency A) i j = true)
    (hdown : ∀ i, (1-1/10000)*liftWeight (liftWeight w u) r i ≤ w' i)
    (hup : ∀ i, w' i ≤ (1+1/10000)*liftWeight (liftWeight w u) r i) :
    beta (graphMatrix A' w') ≤ (total w')^2 / 25 := by
  obtain ⟨c,he⟩ := exists_eq_beta (graphMatrix A w)
  obtain ⟨c',hh⟩ := sharp_after_double_perturb_delete A w hw hs ht u r hu hr hW c (he ▸ hc)
    A' w' hsub hdown hup
  exact (beta_le_defect _ c').trans hh

#print axioms weighted_mantel
#print axioms triangleFree_double_cut
#print axioms sharp_after_double_perturb_delete
#print axioms liftAdjacency_triangleFree
#print axioms triangleFree_double_beta
#print axioms robust_triangleFree_double_beta
end
end WeightedMycielski

