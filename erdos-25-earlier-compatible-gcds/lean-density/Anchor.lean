import Transport

open scoped BigOperators
namespace EarlierGCD

theorem rowsFraction_mono (q a : ℕ → ℕ) (S T : Finset ℕ)
    (hq : ∀ i, 0 < q i) (hST : S ⊆ T) : rowsFraction q a S ≤ rowsFraction q a T := by
  have hP := rowsPeriod_pos q T hq
  rw [← rowsFraction_common_period q a S _ hq hP
    (fun i hi => Finset.dvd_prod_of_mem q (hST hi))]
  unfold rowsFraction fraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (slice (rowsPeriod q T) (rowsEvent q a S)).card ≤
      (slice (rowsPeriod q T) (rowsEvent q a T)).card from Finset.card_le_card
        fun _ hn => by
          obtain ⟨hL,i,hi,hc⟩ := mem_slice.mp hn
          exact mem_slice.mpr ⟨hL,i,hST hi,hc⟩)

theorem rowsFraction_union_incompatible (q a : ℕ → ℕ) (S T : Finset ℕ)
    (hq : ∀ i, 0 < q i)
    (hC : ∀ i ∈ S, ∀ j ∈ T, ¬ Compatible (q i) (a i) (q j) (a j)) :
    rowsFraction q a (S∪T) = rowsFraction q a S + rowsFraction q a T := by
  classical
  let L := rowsPeriod q (S∪T)
  have hL := rowsPeriod_pos q (S∪T) hq
  have hLS (i : ℕ) (hi : i ∈ S) : q i ∣ L := Finset.dvd_prod_of_mem q (Finset.mem_union_left T hi)
  have hLT (i : ℕ) (hi : i ∈ T) : q i ∣ L := Finset.dvd_prod_of_mem q (Finset.mem_union_right S hi)
  rw [← rowsFraction_common_period q a S L hq hL hLS,
    ← rowsFraction_common_period q a T L hq hL hLT]
  have hU : slice L (rowsEvent q a (S∪T)) = slice L (rowsEvent q a S) ∪ slice L (rowsEvent q a T) := by
    ext n
    simp only [mem_slice,Finset.mem_union,rowsEvent]
    constructor
    · rintro ⟨h,i,hi|hi,hR⟩
      · exact Or.inl ⟨h,i,hi,hR⟩
      · exact Or.inr ⟨h,i,hi,hR⟩
    · rintro (⟨h,i,hi,hR⟩|⟨h,i,hi,hR⟩)
      · exact ⟨h,i,Or.inl hi,hR⟩
      · exact ⟨h,i,Or.inr hi,hR⟩
  have hd : Disjoint (slice L (rowsEvent q a S)) (slice L (rowsEvent q a T)) := by
    apply Finset.disjoint_left.mpr
    intro n hS hT
    obtain ⟨_,i,hi,ha⟩ := mem_slice.mp hS
    obtain ⟨_,j,hj,hb⟩ := mem_slice.mp hT
    exact hC i hi j hj (compatible_iff_joint.mpr ⟨n,ha,hb⟩)
  unfold rowsFraction fraction
  change ((slice L (rowsEvent q a (S∪T))).card : ℝ)/L = _
  rw [hU,Finset.card_union_of_disjoint hd,Nat.cast_add,add_div]

def incompatibleWith (q a : ℕ → ℕ) (I : Set ℕ) (S : Finset ℕ) : Set ℕ :=
  {i ∈ I | ∀ j ∈ S, ¬ Compatible (q j) (a j) (q i) (a i)}

theorem incompatible_footSup (q a : ℕ → ℕ) (I : Set ℕ) (S : Finset ℕ)
    (hq : ∀ i, 0 < q i) (hS : (↑S : Set ℕ) ⊆ I) :
    footSup q a (incompatibleWith q a I S) ≤ footSup q a I - rowsFraction q a S := by
  apply csSup_le (finiteFractions_nonempty ..)
  rintro b ⟨T,hT,rfl⟩
  have hTI : (↑T : Set ℕ) ⊆ I := fun _ hi => (hT hi).1
  have hC : ∀ i ∈ S, ∀ j ∈ T, ¬ Compatible (q i) (a i) (q j) (a j) :=
    fun _ hi _ hj => (hT hj).2 _ hi
  have hST := rowsFraction_le_sup q a I (S∪T) (by simpa using Set.union_subset hS hTI)
  rw [rowsFraction_union_incompatible q a S T hq hC] at hST
  linarith

noncomputable def anchorPrefix (I : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun i => i ∈ I

theorem mem_anchorPrefix {I : Set ℕ} {N i : ℕ} : i ∈ anchorPrefix I N ↔ i < N ∧ i ∈ I := by
  classical
  simp [anchorPrefix]

/-- One finite prefix of any group makes all incompatible deletions small,
uniformly over all positive cutoffs. Compatible rows are handled separately. -/
theorem prefix_anchor_excludes_little (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ X : ℕ, 0 < X →
      ((deletedBy q a (incompatibleWith q a I (anchorPrefix I N)) X).card : ℝ)/X < ε := by
  let C : ℝ := 2*(K : ℝ)+2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨S,hS,hNear⟩ := rowsFraction_approx_sup q a I (ε/C) (div_pos hε hC)
  let N := S.sup id + 1
  have hE : S ⊆ anchorPrefix I N :=
    fun i hi => mem_anchorPrefix.mpr ⟨Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi),hS hi⟩
  have hL := rowsFraction_mono q a S (anchorPrefix I N) hq hE
  let U := incompatibleWith q a I (anchorPrefix I N)
  have hU : U ⊆ I := fun _ h => h.1
  have hSmall := incompatible_footSup q a I (anchorPrefix I N) hq
    (fun _ hi => (mem_anchorPrefix.mp hi).2)
  have hSmall' : footSup q a U < ε/C := by
    dsimp [U]
    linarith
  refine ⟨N,fun X hX => ?_⟩
  have hB := uniform_cutoff_bound q a U X K hX hq
    (fun i hi => (Finset.card_le_card (earlierGCDBy_mono q a hU i)).trans (hK i (hU hi)))
  have hMul : C*footSup q a U < ε := by
    rw [lt_div_iff₀ hC] at hSmall'
    simpa [mul_comm] using hSmall'
  exact hB.trans_lt hMul


def linked (q a : ℕ → ℕ) (I : Set ℕ) (j d : ℕ) : Set ℕ :=
  {i ∈ I | j < i ∧ Compatible (q j) (a j) (q i) (a i) ∧ Nat.gcd (q i) (q j) = d}

def quotientModuli (q : ℕ → ℕ) (d : ℕ) (i : ℕ) := max 1 (q i/d)

def quotientResidues (a : ℕ → ℕ) (d : ℕ) (i : ℕ) := a i/d

theorem compatible_comm {q r a b : ℕ} :
    Compatible q a r b ↔ Compatible r b q a := by
  rw [compatible_iff_joint,compatible_iff_joint]
  exact exists_congr fun _ => and_comm

theorem linked_affine (q a : ℕ → ℕ) (I : Set ℕ) (j d : ℕ)
    (_hd : 0 < d) (hq : ∀ i, 0 < q i) {i : ℕ} (hi : i ∈ linked q a I j d) :
    q i = d*quotientModuli q d i ∧ a i = a j%d + d*quotientResidues a d i := by
  obtain ⟨_,_,hc,hg⟩ := hi
  have hdiv : d ∣ q i := hg ▸ Nat.gcd_dvd_left _ _
  have hQ : d*(q i/d) = q i := Nat.mul_div_cancel' hdiv
  have hm : 1 ≤ q i/d := by
    by_contra! he
    have hz : q i/d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he)
    rw [hz,mul_zero] at hQ
    exact (hq i).ne' hQ.symm
  have hn : a i ≡ a j [MOD d] := Nat.modEq_iff_dvd.mpr
    (show (d : ℤ) ∣ (a j : ℤ) - a i from by simpa [Compatible,Nat.gcd_comm (q j),hg] using hc)
  constructor
  · simpa [quotientModuli,max_eq_right hm] using hQ.symm
  · change a i % d = a j % d at hn
    rw [← hn,quotientResidues,Nat.mod_add_div]

theorem linked_budget_drop (q a : ℕ → ℕ) (I : Set ℕ) (j d K : ℕ)
    (hd : 1 < d) (hq : ∀ i, 0 < q i) (hj : j ∈ I)
    (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    ∀ i ∈ linked q a I j d,
      (earlierGCDBy (quotientModuli q d) (quotientResidues a d) (linked q a I j d) i).card + 1 ≤ K := by
  classical
  intro i hi
  let J := linked q a I j d
  let Q := quotientModuli q d
  let A := quotientResidues a d
  have hd0 : 0 < d := Nat.zero_lt_one.trans hd
  have hAF := linked_affine q a I j d hd0 hq hi
  let g : ℕ ↪ ℕ := ⟨fun x => d*x, fun _ _ hh => Nat.eq_of_mul_eq_mul_left hd0 hh⟩
  obtain ⟨hiI,hiJ,hcj,hg⟩ := hi
  have hAnchor : d ∈ earlierGCDBy q a I i :=
    mem_earlierGCDBy.mpr ⟨j,hiJ,hj,compatible_comm.mp hcj,hd,hg⟩
  have hSub : (earlierGCDBy Q A J i).map g ⊆ (earlierGCDBy q a I i).erase d := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨k,hki,hk,hc,hw1,hgw⟩ := mem_earlierGCDBy.mp hw
    have hBK := linked_affine q a I j d hd0 hq hk
    have hw' : d < d*w := by simpa using Nat.mul_lt_mul_of_pos_left hw1 hd0
    apply Finset.mem_erase.mpr
    refine ⟨hw'.ne',mem_earlierGCDBy.mpr ⟨k,hki,hk.1,?_,hd.trans hw',?_⟩⟩
    · rw [hAF.1,hAF.2,hBK.1,hBK.2]
      exact (compatible_scale hd0).mpr hc
    · change Nat.gcd (q i) (q k) = d*w
      rw [hAF.1,hBK.1,Nat.gcd_mul_left,hgw]
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_map,Finset.card_erase_of_mem hAnchor] at hCard
  have hPos := Finset.card_pos.mpr ⟨_,hAnchor⟩
  have hKi := hK i hiI
  change (earlierGCDBy Q A J i).card + 1 ≤ K
  omega

theorem linked_eligible_affine (q a : ℕ → ℕ) (I : Set ℕ) (j d : ℕ)
    (hd : 0 < d) (hq : ∀ i, 0 < q i) (i t : ℕ)
    (hi : i ∈ linked q a I j d) :
    Eligible (q i) (a i) ((a j)%d+d*t) ↔
      Eligible (quotientModuli q d i) (quotientResidues a d i) t := by
  have h := linked_affine q a I j d hd hq hi
  rw [h.1,h.2]
  exact eligible_affine hd (Nat.mod_lt _ hd)

theorem linked_point_coordinates (q a : ℕ → ℕ) (I : Set ℕ) (j d : ℕ)
    (hd : 0 < d) (hq : ∀ i, 0 < q i) (i n : ℕ) (hi : i ∈ linked q a I j d)
    (he : Eligible (q i) (a i) n) :
    n = (a j)%d + d*(n/d) ∧ Eligible (quotientModuli q d i) (quotientResidues a d i) (n/d) := by
  have ⟨hQ,hA⟩ := linked_affine q a I j d hd hq hi
  have hD : d ∣ q i := ⟨_,hQ⟩
  have hM := he.2.of_dvd hD
  change n%d = a i%d at hM
  have hf : a i%d = (a j)%d := by
    rw [hA,Nat.add_mod,Nat.mul_mod_right,add_zero,Nat.mod_mod,Nat.mod_mod]
  have hn : n = (a j)%d+d*(n/d) := by
    rw [← hf,← hM,Nat.mod_add_div]
  refine ⟨hn,(linked_eligible_affine q a I j d hd hq i (n/d) hi).mp ?_⟩
  exact hn ▸ he


noncomputable def missed (q a : ℕ → ℕ) (I : Set ℕ) (S : Finset ℕ) (X : ℕ) : Finset ℕ :=
  deletedBy q a I X \ deletedBy q a (↑S : Set ℕ) X

theorem missed_mem {q a : ℕ → ℕ} {I : Set ℕ} {S : Finset ℕ} {X n : ℕ} :
    n ∈ missed q a I S X ↔ n ∈ deletedBy q a I X ∧ n ∉ deletedBy q a (↑S : Set ℕ) X := by
  simp [missed]

def UniformApprox (q a : ℕ → ℕ) (I : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ I ∧ ∀ X : ℕ, 0 < X →
    ((missed q a I S X).card : ℝ)/X < ε

theorem linked_missed_le (q a : ℕ → ℕ) (I : Set ℕ) (j d X : ℕ) (F : Finset ℕ)
    (hd : 0 < d) (hq : ∀ i, 0 < q i) (hF : (↑F : Set ℕ) ⊆ linked q a I j d) :
    (missed q a (linked q a I j d) F X).card ≤
      (missed (quotientModuli q d) (quotientResidues a d) (linked q a I j d) F X).card := by
  let J := linked q a I j d
  let Q := quotientModuli q d
  let A := quotientResidues a d
  have hQuot : ∀ n ∈ deletedBy q a J X, n = a j%d+d*(n/d) ∧ n/d ∈ deletedBy Q A J X := by
    intro n hn
    obtain ⟨⟨_,hX⟩,i,hi,he⟩ := mem_deletedBy.mp hn
    obtain ⟨hc,he'⟩ := linked_point_coordinates q a I j d hd hq i n hi he
    have hQ1 : 1 ≤ Q i := le_max_left _ _
    exact ⟨hc,mem_deletedBy.mpr ⟨⟨hQ1.trans he'.1,(Nat.div_le_self _ _).trans hX⟩,i,hi,he'⟩⟩
  change (missed q a J F X).card ≤ (missed Q A J F X).card
  apply Finset.card_le_card_of_injOn (fun n => n/d)
  · intro n hn
    obtain ⟨hJ,hN⟩ := missed_mem.mp hn
    obtain ⟨he,hQd⟩ := hQuot n hJ
    refine missed_mem.mpr ⟨hQd,?_⟩
    intro ht
    obtain ⟨_,i,hi,hE⟩ := mem_deletedBy.mp ht
    have hnE := (linked_eligible_affine q a I j d hd hq i (n/d) (hF hi)).mpr hE
    rw [← he] at hnE
    exact hN (mem_deletedBy.mpr ⟨(mem_deletedBy.mp hJ).1,i,hi,hnE⟩)
  · intro n hn m hm he
    change n/d = m/d at he
    have hN := (hQuot n (missed_mem.mp hn).1).1
    have hM := (hQuot m (missed_mem.mp hm).1).1
    rw [he,← hM] at hN
    exact hN

theorem linked_uniform_approx (q a : ℕ → ℕ) (I : Set ℕ) (j d : ℕ)
    (hd : 0 < d) (hq : ∀ i, 0 < q i)
    (h : UniformApprox (quotientModuli q d) (quotientResidues a d) (linked q a I j d)) :
    UniformApprox q a (linked q a I j d) := by
  intro ε hε
  obtain ⟨F,hF,hx⟩ := h ε hε
  refine ⟨F,hF,fun X hX => ?_⟩
  have hLe := linked_missed_le q a I j d X F hd hq hF
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hLe) (by positivity)).trans_lt (hx X hX)

end EarlierGCD

#print axioms EarlierGCD.rowsFraction_union_incompatible
#print axioms EarlierGCD.incompatible_footSup
#print axioms EarlierGCD.prefix_anchor_excludes_little
#print axioms EarlierGCD.linked_budget_drop
#print axioms EarlierGCD.linked_eligible_affine
#print axioms EarlierGCD.linked_point_coordinates
#print axioms EarlierGCD.linked_missed_le
#print axioms EarlierGCD.linked_uniform_approx
