import Contraction

open scoped BigOperators
namespace EarlierGCD

noncomputable def hits (q a : ℕ → ℕ) (X i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter fun n => Eligible (q i) (a i) n ∧
    ∀ j < i, ¬ Eligible (q j) (a j) n

theorem mem_hits {q a : ℕ → ℕ} {X i n : ℕ} :
    n ∈ hits q a X i ↔ (1 ≤ n ∧ n ≤ X) ∧ Eligible (q i) (a i) n ∧
      ∀ j < i, ¬ Eligible (q j) (a j) n := by
  classical
  simp [hits]

theorem hits_pairwise (q a : ℕ → ℕ) (X : ℕ) :
    Pairwise (fun i j => Disjoint (hits q a X i) (hits q a X j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro n hi hj
  obtain ⟨_,hei,hfi⟩ := mem_hits.mp hi
  obtain ⟨_,hej,hfj⟩ := mem_hits.mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hfj i h hei
  · exact hfi j h hej

theorem card_activated {S : Finset ℕ} {d b X : ℕ} (hd : 0 < d)
    (hS : ∀ n ∈ S, n ≤ X ∧ Eligible d b n) : S.card ≤ X/d := by
  have hC : S.card ≤ (Finset.Icc 1 (X/d)).card := Finset.card_le_card_of_injOn (fun n => n/d) ?_ ?_
  · simpa using hC
  · intro n hn
    obtain ⟨hX,hN,_⟩ := hS n hn
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa using hN),Nat.div_le_div_right hX⟩
  · intro n hn m hm he
    obtain ⟨_,_,hnm⟩ := hS n hn
    obtain ⟨_,_,hmm⟩ := hS m hm
    unfold Nat.ModEq at hnm hmm
    have h1 := Nat.mod_add_div n d
    have h2 := Nat.mod_add_div m d
    change n/d = m/d at he
    rw [he,hnm,← hmm] at h1
    exact h1.symm.trans h2

noncomputable def fiber (q a : ℕ → ℕ) (i d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range i).filter fun j =>
    Compatible (q i) (a i) (q j) (a j) ∧ Nat.gcd (q i) (q j) = d

theorem mem_fiber {q a : ℕ → ℕ} {i d j : ℕ} :
    j ∈ fiber q a i d ↔ j < i ∧ Compatible (q i) (a i) (q j) (a j) ∧
      Nat.gcd (q i) (q j) = d := by
  classical
  simp [fiber]

/-- Exact integer form of the first-hit charging inequality for one gcd value. -/
theorem earlier_fiber_card (q a : ℕ → ℕ) (X i d : ℕ) (hd : 0 < d) (hq : ∀ j, 0 < q j) :
    (∑ j ∈ fiber q a i d, (hits q a X j).card) ≤ X/d := by
  classical
  have hDis : (↑(fiber q a i d) : Set ℕ).PairwiseDisjoint (hits q a X) :=
    fun _ _ _ _ h => hits_pairwise q a X h
  rw [← Finset.card_biUnion hDis]
  apply card_activated hd (b:=a i)
  intro n hn
  obtain ⟨j,hj,hnj⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨_,hc,hg⟩ := mem_fiber.mp hj
  obtain ⟨⟨_,hX⟩,⟨hN,hM⟩,_⟩ := mem_hits.mp hnj
  have hdv : d ∣ q j := by rw [← hg]; exact Nat.gcd_dvd_right _ _
  have hdleN : d ≤ n := (Nat.le_of_dvd (hq j) hdv).trans hN
  have ha : a j ≡ a i [MOD d] := Nat.modEq_iff_dvd.mpr (hg ▸ hc)
  exact ⟨hX,hdleN,(hM.of_dvd hdv).trans ha⟩


noncomputable def overlap (q a : ℕ → ℕ) (i j : ℕ) : ℕ := by
  classical
  exact if Compatible (q i) (a i) (q j) (a j) then Nat.gcd (q i) (q j) else 0

theorem earlier_row_bound (q a : ℕ → ℕ) (X i K : ℕ) (hq : ∀ j, 0 < q j)
    (hK : (earlierGCD q a i).card ≤ K) :
    (∑ j ∈ Finset.range i, overlap q a i j * (hits q a X j).card) ≤
      (∑ j ∈ Finset.range i, (hits q a X j).card) + K*X := by
  classical
  let g := Nat.gcd (q i) ∘ q
  let w := fun j => (hits q a X j).card
  let E := (Finset.range i).filter fun j =>
    Compatible (q i) (a i) (q j) (a j) ∧ 1 < g j
  have hg : ∀ j ∈ E, g j ∈ earlierGCD q a i := by
    intro j hj
    obtain ⟨hj,hc,hd⟩ := Finset.mem_filter.mp hj
    exact mem_earlierGCD.mpr ⟨j,Finset.mem_range.mp hj,hc,hd,rfl⟩
  have hGroup : ∀ d ∈ earlierGCD q a i, (E.filter (g · = d)) = fiber q a i d := by
    intro d hd
    obtain ⟨_,_,_,hd1,_⟩ := mem_earlierGCD.mp hd
    ext j
    simp only [E,Finset.mem_filter,Finset.mem_range,mem_fiber]
    change ((j < i ∧ Compatible (q i) (a i) (q j) (a j) ∧ 1 < g j) ∧ g j = d)
      ↔ j < i ∧ Compatible (q i) (a i) (q j) (a j) ∧ g j = d
    constructor
    · rintro ⟨⟨hj,hc,_⟩,he⟩
      exact ⟨hj,hc,he⟩
    · rintro ⟨hj,hc,he⟩
      exact ⟨⟨hj,hc,he ▸ hd1⟩,he⟩
  have hRow : (∑ j ∈ E, g j*w j) ≤ K*X := by
    rw [← Finset.sum_fiberwise_of_maps_to hg (fun j => g j*w j)]
    calc
      _ ≤ ∑ _d ∈ earlierGCD q a i, X := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨_,_,_,hd1,_⟩ := mem_earlierGCD.mp hd
        calc
          _ = ∑ j ∈ E.filter (g · = d), d*w j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [(Finset.mem_filter.mp hj).2]
          _ = d * ∑ j ∈ fiber q a i d, w j := by rw [Finset.mul_sum,hGroup d hd]
          _ ≤ d*(X/d) := Nat.mul_le_mul_left _ (earlier_fiber_card q a X i d (by omega) hq)
          _ ≤ X := Nat.mul_div_le X d
      _ ≤ K*X := by simpa using Nat.mul_le_mul_right X hK
  calc
    _ ≤ ∑ j ∈ Finset.range i, (w j + if j ∈ E then g j*w j else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      unfold overlap
      by_cases hC : Compatible (q i) (a i) (q j) (a j)
      · by_cases hG : 1 < g j
        · have hE : j ∈ E := Finset.mem_filter.mpr ⟨hj,hC,hG⟩
          simp [hC,hE,w,g]
        · have hg' : (q i).gcd (q j) ≤ 1 := by simpa [g] using (not_lt.mp hG)
          simp only [hC,if_true]
          exact (Nat.mul_le_mul_right _ hg').trans (by simp [w])
      · simp [hC]
    _ = (∑ j ∈ Finset.range i, w j) + (∑ j ∈ E, g j*w j) := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      congr 2
      ext j
      simp [E]
    _ ≤ _ := Nat.add_le_add_left hRow _


noncomputable def mass (q a : ℕ → ℕ) (X N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, (hits q a X i).card

/-- The unnormalized exact second-moment expression after simultaneous CRT. -/
noncomputable def energy (q a : ℕ → ℕ) (X N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N,
    (q i*(hits q a X i).card^2 +
      2*(hits q a X i).card*(∑ j ∈ Finset.range i, overlap q a i j * (hits q a X j).card))

theorem mass_le (q a : ℕ → ℕ) (X N : ℕ) : mass q a X N ≤ X := by
  classical
  unfold mass
  have hDis : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (hits q a X) :=
    fun _ _ _ _ h => hits_pairwise q a X h
  rw [← Finset.card_biUnion hDis]
  have hS : (Finset.range N).biUnion (hits q a X) ⊆ Finset.Icc 1 X := by
    intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_Icc.mpr (mem_hits.mp hj).1
  simpa using Finset.card_le_card hS

/-- The first-hit second-moment energy inequality of the published theorem,
with no stipulated mass caps and no bounded numerical gcd magnitudes. -/
theorem energy_le (q a : ℕ → ℕ) (X N K : ℕ) (hq : ∀ j, 0 < q j)
    (hK : ∀ i < N, (earlierGCD q a i).card ≤ K) :
    energy q a X N ≤ (mass q a X N)^2 + (2*K+1)*X*(mass q a X N) := by
  induction N with
  | zero => simp [energy,mass]
  | succ N ih =>
    have ih' := ih fun i hi => hK i (hi.trans (Nat.lt_succ_self N))
    let w := (hits q a X N).card
    let S := mass q a X N
    have wB : w ≤ X/q N := by
      apply card_activated (hq N) (b:=a N)
      intro n hn
      have h := mem_hits.mp hn
      exact ⟨h.1.2,h.2.1⟩
    have hdiag0 : q N*w ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (hq N)).mp wB
    have hdiag : q N*w^2 ≤ X*w := by
      calc
        _ = (q N*w)*w := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hdiag0
    have hrow := earlier_row_bound q a X N K hq (hK N (Nat.lt_succ_self N))
    change (∑ j ∈ Finset.range N, overlap q a N j * (hits q a X j).card) ≤ S + K*X at hrow
    nth_rw 1 [energy, Finset.sum_range_succ]
    rw [show mass q a X (N+1) = S+w by simp [mass,w,S,Finset.sum_range_succ]]
    change energy q a X N + (q N*w^2 + 2*w*(∑ j ∈ Finset.range N,
      overlap q a N j * (hits q a X j).card)) ≤ (S+w)^2+(2*K+1)*X*(S+w)
    calc
      _ ≤ (S^2+(2*K+1)*X*S) + (X*w + 2*w*(S+K*X)) :=
        Nat.add_le_add ih' (Nat.add_le_add hdiag (Nat.mul_le_mul_left _ hrow))
      _ ≤ _ := by nlinarith [Nat.zero_le (w*w)]


noncomputable def deleted (q a : ℕ → ℕ) (X N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter fun n => ∃ i < N, Eligible (q i) (a i) n

theorem mass_eq_deleted (q a : ℕ → ℕ) (X N : ℕ) :
    mass q a X N = (deleted q a X N).card := by
  classical
  have hDis : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (hits q a X) :=
    fun _ _ _ _ h => hits_pairwise q a X h
  unfold mass
  rw [← Finset.card_biUnion hDis]
  congr 1
  ext n
  simp only [Finset.mem_biUnion,Finset.mem_range,deleted,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,hni⟩
    obtain ⟨hX,he,_⟩ := mem_hits.mp hni
    exact ⟨hX,i,hi,he⟩
  · rintro ⟨hX,i,hi,he⟩
    have hEx : ∃ j, Eligible (q j) (a j) n := ⟨i,he⟩
    have hmin := Nat.find_min' hEx he
    exact ⟨Nat.find hEx,hmin.trans_lt hi,mem_hits.mpr
      ⟨hX,Nat.find_spec hEx, fun _ hj => Nat.find_min hEx hj⟩⟩

/-- The real-valued conclusion of the finite argument from the Cauchy
input. No implicit positivity or division-by-zero steps are needed. -/
theorem finite_bounds_from_cauchy (q a : ℕ → ℕ) (X N K : ℕ) (hX : 0 < X)
    (hq : ∀ j, 0 < q j) (hK : ∀ i < N, (earlierGCD q a i).card ≤ K)
    (β : ℝ) (hβ : 0 ≤ β)
    (hCS : ((mass q a X N : ℕ) : ℝ)^2 ≤ β * (energy q a X N : ℝ)) :
    let α : ℝ := (deleted q a X N).card / (X : ℝ)
    α ≤ (2*(K : ℝ)+2)*β ∧
      (β < 1 → α ≤ (2*(K : ℝ)+1)*β/(1-β)) := by
  dsimp
  rw [← mass_eq_deleted]
  let A : ℝ := mass q a X N
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hAX : A ≤ X := by dsimp [A]; exact_mod_cast mass_le q a X N
  have hM : (energy q a X N : ℝ) ≤ A^2+(2*(K : ℝ)+1)*X*A := by
    dsimp [A]
    exact_mod_cast energy_le q a X N K hq hK
  have hQ : A^2 ≤ β*(A^2+(2*(K : ℝ)+1)*X*A) :=
    hCS.trans (mul_le_mul_of_nonneg_left hM hβ)
  by_cases hz : A = 0
  · change A/(X : ℝ) ≤ _ ∧ (_ → A/(X : ℝ) ≤ _)
    rw [hz,zero_div]
    exact ⟨by positivity, fun h => div_nonneg (by positivity) (by linarith)⟩
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
  have ht : A ≤ β*(A+(2*(K : ℝ)+1)*X) := by
    apply (mul_le_mul_iff_right₀ hAp).mp
    calc
      _ = A^2 := by ring
      _ ≤ β*(A^2+(2*(K : ℝ)+1)*X*A) := hQ
      _ = _ := by ring
  change A/(X : ℝ) ≤ _ ∧ (_ → A/(X : ℝ) ≤ _)
  constructor
  · apply (div_le_iff₀ hX').mpr
    calc
      _ ≤ β*((X : ℝ)+(2*(K : ℝ)+1)*X) :=
        ht.trans (mul_le_mul_of_nonneg_left (add_le_add_left hAX _) hβ)
      _ = _ := by ring
  · intro h
    have h1 : 0 < 1-β := by linarith
    apply (le_div_iff₀ h1).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hX').mpr
    linarith


/-- Finite-support Cauchy–Schwarz on one period. The two average identities
can subsequently be instantiated by a separate CRT multiplicity calculation. -/
theorem finite_support_cauchy (L : ℕ) (hL : 0 < L) (U : Finset ℕ)
    (hU : U ⊆ Finset.range L) (f : ℕ → ℝ) (A M : ℝ)
    (hf : ∀ n ∈ Finset.range L, n ∉ U → f n = 0)
    (hA : (∑ n ∈ Finset.range L, f n) = L*A)
    (hM : (∑ n ∈ Finset.range L, f n^2) = L*M) :
    A^2 ≤ (U.card / (L : ℝ))*M := by
  have hS : ∑ n ∈ U, f n = ∑ n ∈ Finset.range L, f n := Finset.sum_subset hU hf
  have hS2 : ∑ n ∈ U, f n^2 = ∑ n ∈ Finset.range L, f n^2 :=
    Finset.sum_subset hU fun n hn hno => by simp [hf n hn hno]
  have H := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hS,hS2,hA,hM] at H
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hL')).mp
  calc
    _ = ((L : ℝ)*A)^2 := by ring
    _ ≤ _ := H
    _ = _ := by field_simp

end EarlierGCD

#print axioms EarlierGCD.card_activated
#print axioms EarlierGCD.earlier_fiber_card
#print axioms EarlierGCD.earlier_row_bound
#print axioms EarlierGCD.mass_le
#print axioms EarlierGCD.energy_le
#print axioms EarlierGCD.mass_eq_deleted
#print axioms EarlierGCD.finite_bounds_from_cauchy
#print axioms EarlierGCD.finite_support_cauchy

