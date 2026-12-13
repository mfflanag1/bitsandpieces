import Anchor

open scoped BigOperators
namespace EarlierGCD

theorem deletedBy_mono (q a : ℕ → ℕ) (X : ℕ) {I J : Set ℕ} (h : I ⊆ J) :
    deletedBy q a I X ⊆ deletedBy q a J X := by
  intro n hn
  obtain ⟨hX,i,hi,hE⟩ := mem_deletedBy.mp hn
  exact mem_deletedBy.mpr ⟨hX,i,h hi,hE⟩

theorem missed_mono_witness (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ)
    {S T : Finset ℕ} (h : S ⊆ T) : missed q a I T X ⊆ missed q a I S X := by
  intro n hn
  obtain ⟨h1,h2⟩ := missed_mem.mp hn
  exact missed_mem.mpr ⟨h1, fun hs => h2 (deletedBy_mono q a X (show (↑S : Set ℕ) ⊆ T from h) hs)⟩

theorem missed_cover (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ)
    {σ : Type*} (T : Finset σ) (G : σ → Set ℕ) (F : σ → Finset ℕ) (B : Finset ℕ)
    (hCov : ∀ i ∈ I, i ∉ B → ∃ k ∈ T, i ∈ G k) (hF : ∀ k ∈ T, F k ⊆ B) :
    (missed q a I B X).card ≤ ∑ k ∈ T, (missed q a (G k) (F k) X).card := by
  classical
  have hS : missed q a I B X ⊆ T.biUnion (fun k => missed q a (G k) (F k) X) := by
    intro n hn
    obtain ⟨h1,h2⟩ := missed_mem.mp hn
    obtain ⟨hx,i,hi,hE⟩ := mem_deletedBy.mp h1
    have hiB : i ∉ B := fun hb => h2 (mem_deletedBy.mpr ⟨hx,i,hb,hE⟩)
    obtain ⟨k,hk,hG⟩ := hCov i hi hiB
    exact Finset.mem_biUnion.mpr ⟨k,hk,missed_mem.mpr
      ⟨mem_deletedBy.mpr ⟨hx,i,hG,hE⟩,fun hn => h2 (deletedBy_mono q a X
        (show (↑(F k) : Set ℕ) ⊆ ↑B from hF k hk) hn)⟩⟩
  exact (Finset.card_le_card hS).trans Finset.card_biUnion_le

/-- Approximate an overlapping finite family of groups by a single witness. -/
theorem finite_cover_approx (q a : ℕ → ℕ) (I : Set ℕ) {σ : Type*}
    (T : Finset σ) (G : σ → Set ℕ) (hG : ∀ k ∈ T, G k ⊆ I)
    (hApprox : ∀ k ∈ T, UniformApprox q a (G k)) :
    ∀ ε : ℝ, 0 < ε → ∃ B : Finset ℕ, (↑B : Set ℕ) ⊆ I ∧
      ∀ X : ℕ, 0 < X → (∑ k ∈ T, ((missed q a (G k) B X).card : ℝ)/X) < ε := by
  classical
  intro ε hε
  let δ := ε / ((T.card : ℝ)+1)
  have hden : 0 < (T.card : ℝ)+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have ex (k : σ) : ∃ F : Finset ℕ, k ∈ T → ((↑F : Set ℕ) ⊆ G k) ∧
    ∀ X : ℕ, 0 < X → ((missed q a (G k) F X).card : ℝ)/X < δ := by
    by_cases hk : k ∈ T
    · obtain ⟨F,hF,hX⟩ := hApprox k hk δ hδ
      exact ⟨F,fun _ => ⟨hF,hX⟩⟩
    · exact ⟨∅,fun h => False.elim (hk h)⟩
  choose F hF using ex
  let B := T.biUnion F
  have hB : (↑B : Set ℕ) ⊆ I := by
    intro n hn
    obtain ⟨k,hk,hnF⟩ := Finset.mem_biUnion.mp hn
    exact hG k hk ((hF k hk).1 hnF)
  refine ⟨B,hB,fun X hX => ?_⟩
  have hB2 : ∀ k ∈ T, ((missed q a (G k) B X).card : ℝ)/X ≤ δ := by
    intro k hk
    have hFS : F k ⊆ B := fun n hn => Finset.mem_biUnion.mpr ⟨k,hk,hn⟩
    have hc := Finset.card_le_card (missed_mono_witness q a (G k) X hFS)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)).trans ((hF k hk).2 X hX).le
  calc
    _ ≤ ∑ _k ∈ T, δ := Finset.sum_le_sum hB2
    _ = (T.card : ℝ)*δ := by simp
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      nlinarith

theorem finite_group_assembly (q a : ℕ → ℕ) (I : Set ℕ) {σ : Type*}
    (T : Finset σ) (G : σ → Set ℕ) (hG : ∀ k ∈ T, G k ⊆ I)
    (hCov : ∀ i ∈ I, ∃ k ∈ T, i ∈ G k) (hApprox : ∀ k ∈ T, UniformApprox q a (G k)) :
    UniformApprox q a I := by
  intro ε hε
  obtain ⟨B,hB,hSum⟩ := finite_cover_approx q a I T G hG hApprox ε hε
  refine ⟨B,hB,fun X hX => ?_⟩
  have hM := missed_cover q a I X T G (fun _ => B) B (fun i hi _ => hCov i hi) (fun _ _ => subset_rfl)
  have h' : ((missed q a I B X).card : ℝ) ≤ ∑ k ∈ T, ((missed q a (G k) B X).card : ℝ) := by
    exact_mod_cast hM
  calc
    _ ≤ (∑ k ∈ T, ((missed q a (G k) B X).card : ℝ)) / X :=
      div_le_div_of_nonneg_right h' (by positivity)
    _ = _ := Finset.sum_div _ _ _
    _ < ε := hSum X hX


theorem uniformApprox_empty (q a : ℕ → ℕ) : UniformApprox q a ∅ := by
  intro ε hε
  refine ⟨∅,by simp,fun X hX => ?_⟩
  have he : deletedBy q a ∅ X = ∅ := by
    ext n
    simp [mem_deletedBy]
  simpa [missed,he] using hε

theorem subgroup_approx (q a : ℕ → ℕ) (I : Set ℕ) (K p : ℕ) (hp : p.Prime)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K)
    (hpD : ∀ i ∈ I, p ∣ q i)
    (hLinked : ∀ j ∈ I, ∀ d, 1 < d → UniformApprox q a (linked q a I j d)) :
    UniformApprox q a I := by
  classical
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨N,hBad⟩ := prefix_anchor_excludes_little q a I K hq hK (ε/2) hhalf
  let S := anchorPrefix I N
  let L := (∑ j ∈ S, q j) + 1
  let T : Finset (ℕ×ℕ) := S ×ˢ ((Finset.range L).filter fun d => 1 < d)
  let G := fun t : ℕ×ℕ => linked q a I t.1 t.2
  have hS : (↑S : Set ℕ) ⊆ I := fun _ hi => (mem_anchorPrefix.mp hi).2
  have hG : ∀ k ∈ T, G k ⊆ I := fun _ _ _ h => h.1
  have hApprox : ∀ k ∈ T, UniformApprox q a (G k) := by
    intro k hk
    have hh := Finset.mem_product.mp hk
    exact hLinked k.1 (hS hh.1) k.2 (Finset.mem_filter.mp hh.2).2
  obtain ⟨A,hAI,hSum⟩ := finite_cover_approx q a I T G hG hApprox (ε/2) hhalf
  let B := S∪A
  refine ⟨B,by simpa [B] using Set.union_subset hS hAI,?_⟩
  intro X hX
  let V : Finset (Option (ℕ×ℕ)) := insert none (T.map ⟨some,Option.some_injective _⟩)
  let C : Option (ℕ×ℕ) → Set ℕ := fun t =>
    t.elim (incompatibleWith q a I S) G
  have hCov : ∀ i ∈ I, i ∉ B → ∃ k ∈ V, i ∈ C k := by
    intro i hi hB
    by_cases hbad : i ∈ incompatibleWith q a I S
    · exact ⟨none,Finset.mem_insert_self ..,hbad⟩
    · have hJ : ∃ j ∈ S, Compatible (q j) (a j) (q i) (a i) := by
        by_contra! h
        exact hbad ⟨hi,h⟩
      obtain ⟨j,hj,hc⟩ := hJ
      have hJN := (mem_anchorPrefix.mp hj).1
      have hIN : N ≤ i := by
        by_contra! hh
        exact hB (Finset.mem_union_left A (mem_anchorPrefix.mpr ⟨hh,hi⟩))
      let d := Nat.gcd (q i) (q j)
      have hD : d ∣ q j := Nat.gcd_dvd_right _ _
      have hL : d < L := Nat.lt_succ_of_le ((Nat.le_of_dvd (hq j) hD).trans
        (Finset.single_le_sum (fun k _ => Nat.zero_le (q k)) hj))
      have hPd : p ∣ d := Nat.dvd_gcd (hpD i hi) (hpD j (hS hj))
      have hd : 1 < d := hp.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ (hq i)) hPd)
      have hT : (j,d) ∈ T := Finset.mem_product.mpr
        ⟨hj,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL,hd⟩⟩
      exact ⟨some (j,d),Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨(j,d),hT,rfl⟩),
        hi,hJN.trans_le hIN,hc,rfl⟩
  have hCount := missed_cover q a I X V C (fun _ => B) B hCov (fun _ _ => subset_rfl)
  have hCount' : ((missed q a I B X).card : ℝ) ≤ ∑ k ∈ V, ((missed q a (C k) B X).card : ℝ) := by
    exact_mod_cast hCount
  have hv : none ∉ T.map (⟨some,Option.some_injective _⟩ : (ℕ×ℕ) ↪ Option (ℕ×ℕ)) := by simp
  have hError : ((missed q a (C none) B X).card : ℝ)/X < ε/2 := by
    have hLe : (missed q a (C none) B X).card ≤ (deletedBy q a (C none) X).card :=
      Finset.card_le_card fun _ hn => (missed_mem.mp hn).1
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hLe) (by positivity)).trans_lt (hBad X hX)
  have hSum' : (∑ k ∈ T, ((missed q a (G k) B X).card : ℝ)/X) < ε/2 := by
    apply lt_of_le_of_lt _ (hSum X hX)
    apply Finset.sum_le_sum
    intro k _
    have hs := Finset.card_le_card (missed_mono_witness q a (G k) X
      (show A ⊆ B from Finset.subset_union_right))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  calc
    _ ≤ (∑ k ∈ V, ((missed q a (C k) B X).card : ℝ))/X :=
      div_le_div_of_nonneg_right hCount' (by positivity)
    _ = ((missed q a (C none) B X).card : ℝ)/X +
      ∑ k ∈ T, ((missed q a (G k) B X).card : ℝ)/X := by
        rw [Finset.sum_div]
        simp [V,hv,Finset.sum_map,C]
    _ < ε := by linarith


theorem one_small_group_approx (q a : ℕ → ℕ) (I R : Set ℕ) {σ : Type*}
    (T : Finset σ) (G : σ → Set ℕ) (hG : ∀ k ∈ T, G k ⊆ I)
    (hCov : ∀ i ∈ I, i ∈ R ∨ ∃ k ∈ T, i ∈ G k)
    (hApprox : ∀ k ∈ T, UniformApprox q a (G k)) (ε : ℝ) (hε : 0 < ε)
    (hR : ∀ X : ℕ, 0 < X → ((deletedBy q a R X).card : ℝ)/X < ε/2) :
    ∃ B : Finset ℕ, (↑B : Set ℕ) ⊆ I ∧
      ∀ X : ℕ, 0 < X → ((missed q a I B X).card : ℝ)/X < ε := by
  classical
  obtain ⟨B,hB,hSum⟩ := finite_cover_approx q a I T G hG hApprox (ε/2) (by positivity)
  refine ⟨B,hB,fun X hX => ?_⟩
  let V : Finset (Option σ) := insert none (T.map ⟨some,Option.some_injective _⟩)
  let C : Option σ → Set ℕ := fun t => t.elim R G
  have hc : ∀ i ∈ I, i ∉ B → ∃ k ∈ V, i ∈ C k := by
    intro i hi _
    rcases hCov i hi with h|⟨k,hk,h⟩
    · exact ⟨none,Finset.mem_insert_self ..,h⟩
    · exact ⟨some k,Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨k,hk,rfl⟩),h⟩
  have hCount := missed_cover q a I X V C (fun _ => B) B hc (fun _ _ => subset_rfl)
  have hCount' : ((missed q a I B X).card : ℝ) ≤ ∑ k ∈ V, ((missed q a (C k) B X).card : ℝ) := by
    exact_mod_cast hCount
  have hv : none ∉ T.map (⟨some,Option.some_injective _⟩ : σ ↪ Option σ) := by simp
  have hError : ((missed q a R B X).card : ℝ)/X < ε/2 := by
    have hLe : (missed q a R B X).card ≤ (deletedBy q a R X).card :=
      Finset.card_le_card fun _ hn => (missed_mem.mp hn).1
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hLe) (by positivity)).trans_lt (hR X hX)
  calc
    _ ≤ (∑ k ∈ V, ((missed q a (C k) B X).card : ℝ))/X :=
      div_le_div_of_nonneg_right hCount' (by positivity)
    _ = ((missed q a R B X).card : ℝ)/X +
      ∑ k ∈ T, ((missed q a (G k) B X).card : ℝ)/X := by
        rw [Finset.sum_div]
        simp [V,hv,Finset.sum_map,C]
    _ < ε := by linarith [hSum X hX]

end EarlierGCD

#print axioms EarlierGCD.finite_cover_approx
#print axioms EarlierGCD.subgroup_approx
#print axioms EarlierGCD.one_small_group_approx
