import Assembly

open Filter
open scoped Topology BigOperators
namespace EarlierGCD

noncomputable def deletionFraction (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ) : ℝ :=
  (deletedBy q a I X).card / (X : ℝ)

theorem finite_rows_natural_density (q a : ℕ → ℕ) (T : Finset ℕ)
    (hq : ∀ i, 0 < q i) :
    Tendsto (deletionFraction q a (↑T : Set ℕ)) atTop (𝓝 (rowsFraction q a T)) := by
  classical
  let N := T.card
  let e := T.orderEmbOfFin (show T.card = N from rfl)
  let Q := fun i => if hi : i < N then q (e ⟨i,hi⟩) else 1
  let A := fun i => if hi : i < N then a (e ⟨i,hi⟩) else 0
  have hQ (i : ℕ) (hi : i < N) : Q i = q (e ⟨i,hi⟩) := dif_pos hi
  have hA (i : ℕ) (hi : i < N) : A i = a (e ⟨i,hi⟩) := dif_pos hi
  have heT (i : Fin N) : e i ∈ T := T.orderEmbOfFin_mem rfl i
  have hSurj {i : ℕ} (hi : i ∈ T) : ∃ j : Fin N, e j = i :=
    show i ∈ Set.range e from (T.range_orderEmbOfFin rfl).symm ▸ hi
  have hDiv : ∀ i < N, Q i ∣ rowsPeriod q T := by
    intro i hi
    rw [hQ _ hi]
    exact Finset.dvd_prod_of_mem _ (heT ⟨i,hi⟩)
  have hDel (X : ℕ) : deleted Q A X N = deletedBy q a (↑T : Set ℕ) X := by
    ext n
    simp only [deleted,Finset.mem_filter,Finset.mem_Icc,mem_deletedBy]
    constructor
    · rintro ⟨hn,i,hi,h⟩
      rw [hQ _ hi,hA _ hi] at h
      exact ⟨hn,e ⟨i,hi⟩,heT ⟨i,hi⟩,h⟩
    · rintro ⟨hn,i,hi,h⟩
      obtain ⟨j,hj⟩ := hSurj hi
      refine ⟨hn,j,j.isLt,?_⟩
      rwa [hQ _ j.isLt,hA _ j.isLt,hj]
  have hFoot : footprint Q A (rowsPeriod q T) N = slice (rowsPeriod q T) (rowsEvent q a T) := by
    ext n
    simp only [mem_footprint,mem_slice,rowsEvent]
    constructor
    · rintro ⟨hn,i,hi,h⟩
      rw [hQ _ hi,hA _ hi] at h
      exact ⟨hn,e ⟨i,hi⟩,heT ⟨i,hi⟩,h⟩
    · rintro ⟨hn,i,hi,h⟩
      obtain ⟨j,hj⟩ := hSurj hi
      refine ⟨hn,j,j.isLt,?_⟩
      rwa [hQ _ j.isLt,hA _ j.isLt,hj]
  have ht := finite_prefix_natural_density Q A (rowsPeriod q T) N (rowsPeriod_pos q T hq) hDiv
  change Tendsto (fun X : ℕ => ((deletedBy q a (↑T : Set ℕ) X).card : ℝ)/X) atTop (𝓝 _)
  simpa only [hDel,hFoot,rowsFraction,fraction] using ht

theorem deletionFraction_le_one (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ) (hX : 0 < X) :
    deletionFraction q a I X ≤ 1 := by
  have hC : (deletedBy q a I X).card ≤ X := by
    have hS : deletedBy q a I X ⊆ Finset.Icc 1 X := fun _ hn => Finset.mem_Icc.mpr (mem_deletedBy.mp hn).1
    simpa using Finset.card_le_card hS
  unfold deletionFraction
  rw [div_le_iff₀ (show (0 : ℝ) < X by exact_mod_cast hX),one_mul]
  exact_mod_cast hC

theorem deletion_difference (q a : ℕ → ℕ) (I : Set ℕ) (S : Finset ℕ) (X : ℕ)
    (hS : (↑S : Set ℕ) ⊆ I) :
    ((missed q a I S X).card : ℝ)/X =
      deletionFraction q a I X - deletionFraction q a (↑S : Set ℕ) X := by
  have hs := deletedBy_mono q a X hS
  have hcard := Finset.card_le_card hs
  unfold missed deletionFraction
  rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub hcard,sub_div]

theorem approximation_of_sup_one (q a : ℕ → ℕ) (I : Set ℕ) (hq : ∀ i, 0 < q i)
    (hβ : footSup q a I = 1) : UniformApprox q a I := by
  classical
  intro ε hε
  obtain ⟨S,hSI,hS⟩ := rowsFraction_approx_sup q a I ε hε
  rw [hβ] at hS
  have hEv : ∀ᶠ X in atTop, 1-ε < deletionFraction q a (↑S : Set ℕ) X :=
    (tendsto_order.1 (finite_rows_natural_density q a S hq)).1 _ hS
  obtain ⟨X₀,hEv⟩ := eventually_atTop.1 hEv
  obtain ⟨T,hTI,hT⟩ := deletedBy_finite_witness q a I X₀
  let B := S∪T
  have hBI : (↑B : Set ℕ) ⊆ I := by simpa [B] using Set.union_subset hSI hTI
  refine ⟨B,hBI,?_⟩
  intro X hX
  by_cases hXX : X₀ ≤ X
  · have hMono := Finset.card_le_card (missed_mono_witness q a I X (Finset.subset_union_left : S ⊆ B))
    have hc : ((missed q a I B X).card : ℝ) ≤ (missed q a I S X).card := by exact_mod_cast hMono
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hc (by positivity))
    rw [deletion_difference q a I S X hSI]
    linarith [deletionFraction_le_one q a I X hX, hEv X hXX]
  · have hEmpty : missed q a I B X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h1,h2⟩ := missed_mem.mp hn
      obtain ⟨⟨hPos,hNX⟩,i,hi,hE⟩ := mem_deletedBy.mp h1
      have hNX₀ : n ∈ deletedBy q a I X₀ :=
        mem_deletedBy.mpr ⟨⟨hPos,by omega⟩,i,hi,hE⟩
      rw [← hT] at hNX₀
      obtain ⟨_,j,hj,hEj⟩ := mem_deletedBy.mp hNX₀
      exact h2 (mem_deletedBy.mpr ⟨⟨hPos,hNX⟩,j,Finset.mem_union_right _ hj,hEj⟩)
    simpa [hEmpty] using hε

theorem footSup_le_one (q a : ℕ → ℕ) (I : Set ℕ) : footSup q a I ≤ 1 := by
  apply csSup_le (finiteFractions_nonempty ..)
  rintro b ⟨T,_,rfl⟩
  exact fraction_le_one _ _


/-- Uniform finite approximation for the full ordered-gcd-diversity family. -/
theorem uniform_approximation (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    UniformApprox q a I := by
  classical
  induction K using Nat.strong_induction_on generalizing q a I with
  | h K ih =>
    by_cases hOne : footSup q a I = 1
    · exact approximation_of_sup_one q a I hq hOne
    have hβ : footSup q a I < 1 := lt_of_le_of_ne (footSup_le_one q a I) hOne
    intro ε hε
    obtain ⟨y,hy,hR⟩ := uniform_rough_cutoff_small q a I K hq hK hβ (ε/2) (by positivity)
    let R : Set ℕ := {i ∈ I | Rough y (q i)}
    let T := (Finset.range (y+1)).filter Nat.Prime
    let G := fun p : ℕ => {i ∈ I | p ∣ q i}
    have hG : ∀ p ∈ T, G p ⊆ I := fun _ _ _ h => h.1
    have hCov : ∀ i ∈ I, i ∈ R ∨ ∃ p ∈ T, i ∈ G p := by
      intro i hi
      by_cases hr : Rough y (q i)
      · exact Or.inl ⟨hi,hr⟩
      · unfold Rough at hr
        push Not at hr
        obtain ⟨p,hp,hy',hd⟩ := hr
        exact Or.inr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,hi,hd⟩
    apply one_small_group_approx q a I R T G hG hCov ?_ ε hε hR
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hGp : G p ⊆ I := hG p hp
    have hGK : ∀ i ∈ G p, (earlierGCDBy q a (G p) i).card ≤ K :=
      fun i hi => (Finset.card_le_card (earlierGCDBy_mono q a hGp i)).trans (hK i (hGp hi))
    apply subgroup_approx q a (G p) K p hp' hq hGK (fun _ hi => hi.2)
    intro j hj d hd
    let J := linked q a (G p) j d
    have hDrop := linked_budget_drop q a (G p) j d K hd hq hj hGK
    by_cases hJ : J.Nonempty
    · obtain ⟨i,hi⟩ := hJ
      have hKi := hDrop i hi
      have hPos : 0 < K := by omega
      have hSub : K-1 < K := Nat.sub_lt hPos (by decide)
      apply linked_uniform_approx q a (G p) j d (by omega) hq
      apply ih (K-1) hSub (quotientModuli q d) (quotientResidues a d) J
      · intro i
        exact Nat.zero_lt_one.trans_le (le_max_left _ _)
      · intro i hi
        have ht := hDrop i hi
        exact Nat.le_sub_one_of_lt (Nat.lt_of_succ_le ht)
    · have hj0 : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJ
      change UniformApprox q a J
      rw [hj0]
      exact uniformApprox_empty q a

/-- Natural density of the actual delayed excluded union, with arbitrary
enumeration and the ordered compatible-gcd bound, equals the supremum of
its finite residue footprints. -/
theorem ordered_gcd_natural_density (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    Tendsto (deletionFraction q a I) atTop (𝓝 (footSup q a I)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let ε := footSup q a I - b
    have hε : 0 < ε := sub_pos.mpr hb
    obtain ⟨S,hSI,hS⟩ := rowsFraction_approx_sup q a I ε hε
    have hbS : b < rowsFraction q a S := by dsimp [ε] at hS; linarith
    have he : ∀ᶠ X in atTop, b < deletionFraction q a (↑S : Set ℕ) X :=
      (tendsto_order.mp (finite_rows_natural_density q a S hq)).1 b hbS
    filter_upwards [he] with X HX
    have hc := Finset.card_le_card (deletedBy_mono q a X hSI)
    exact HX.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  · intro b hb
    let ε := (b-footSup q a I)/2
    have hε : 0 < ε := div_pos (sub_pos.mpr hb) (by norm_num)
    obtain ⟨S,hSI,hS⟩ := uniform_approximation q a I K hq hK ε hε
    have hFS := rowsFraction_le_sup q a I S hSI
    have hLT : rowsFraction q a S < footSup q a I + ε := by linarith
    have he : ∀ᶠ X in atTop, deletionFraction q a (↑S : Set ℕ) X < footSup q a I + ε :=
      (tendsto_order.mp (finite_rows_natural_density q a S hq)).2 _ hLT
    filter_upwards [he,eventually_ge_atTop (1:ℕ)] with X hSX h1
    have hM := hS X h1
    rw [deletion_difference q a I S X hSI] at hM
    dsimp [ε] at *
    linarith


noncomputable def complementFraction (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ) : ℝ :=
  (((Finset.Icc 1 X) \ deletedBy q a I X).card : ℝ) / (X : ℝ)

/-- The complementary set of positive integers has natural density 1−β. -/
theorem ordered_gcd_complement_natural_density (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    Tendsto (complementFraction q a I) atTop (𝓝 (1-footSup q a I)) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub
    (ordered_gcd_natural_density q a I K hq hK)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  have hD : deletedBy q a I X ⊆ Finset.Icc 1 X := fun _ hn => Finset.mem_Icc.mpr (mem_deletedBy.mp hn).1
  have hC := Finset.card_le_card hD
  have h1 : (X : ℝ) ≠ 0 := by positivity
  unfold deletionFraction complementFraction
  rw [Finset.card_sdiff_of_subset hD,Nat.cast_sub hC,Nat.card_Icc,show X+1-1=X by omega,sub_div,div_self h1]

end EarlierGCD

#print axioms EarlierGCD.finite_rows_natural_density
#print axioms EarlierGCD.approximation_of_sup_one
#print axioms EarlierGCD.uniform_approximation
#print axioms EarlierGCD.ordered_gcd_natural_density
#print axioms EarlierGCD.ordered_gcd_complement_natural_density
