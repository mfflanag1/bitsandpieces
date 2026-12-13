import Footprint
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators

open scoped BigOperators
namespace EarlierGCD

noncomputable def slice (L : ℕ) (E : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range L).filter E

theorem mem_slice {L : ℕ} {E : ℕ → Prop} {n : ℕ} :
    n ∈ slice L E ↔ n < L ∧ E n := by
  classical
  simp [slice]

def RPeriodic (P : ℕ) (E : ℕ → Prop) : Prop := ∀ n, E (n % P) ↔ E n

theorem slice_card_scale {E : ℕ → Prop} {P L : ℕ} (hP : 0 < P)
    (he : RPeriodic P E) (hPL : P ∣ L) :
    (slice L E).card = (slice P E).card * (L/P) := by
  classical
  have hMap : ∀ n ∈ slice L E, n % P ∈ slice P E := by
    intro n hn
    exact mem_slice.mpr ⟨Nat.mod_lt _ hP,(he _).mpr (mem_slice.mp hn).2⟩
  have hSplit : (slice L E).card = ∑ b ∈ slice P E, ((slice L E).filter fun n => n % P = b).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_true_of_mem hMap).symm
  rw [hSplit]
  calc
    _ = ∑ _b ∈ slice P E, L/P := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hbP,hbE⟩ := mem_slice.mp hb
      have hx : ((slice L E).filter fun n => n % P = b) = residueSet L P b := by
        ext n
        simp only [Finset.mem_filter,mem_slice,mem_residueSet,Nat.ModEq,Nat.mod_eq_of_lt hbP]
        constructor
        · rintro ⟨⟨hn,_⟩,hnB⟩
          exact ⟨hn,hnB⟩
        · rintro ⟨hn,hnB⟩
          exact ⟨⟨hn,(he n).mp (hnB.symm ▸ hbE)⟩,hnB⟩
      rw [hx,residueSet_card _ _ _ hP hPL]
    _ = _ := by simp

noncomputable def fraction (L : ℕ) (E : ℕ → Prop) : ℝ := (slice L E).card / (L : ℝ)

theorem fraction_nonneg (L : ℕ) (E : ℕ → Prop) : 0 ≤ fraction L E := by
  unfold fraction
  positivity

theorem fraction_le_one (L : ℕ) (E : ℕ → Prop) : fraction L E ≤ 1 := by
  classical
  by_cases hL : L = 0
  · simp [fraction,hL]
  have hL' : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  unfold fraction
  apply (div_le_iff₀ hL').mpr
  rw [one_mul]
  exact_mod_cast (show (slice L E).card ≤ L by
    have hS : slice L E ⊆ Finset.range L := fun _ hn => Finset.mem_range.mpr (mem_slice.mp hn).1
    simpa using Finset.card_le_card hS)

theorem fraction_scale {E : ℕ → Prop} {P L : ℕ} (hP : 0 < P) (hL : 0 < L)
    (hE : RPeriodic P E) (hPL : P ∣ L) : fraction L E = fraction P E := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  unfold fraction
  rw [div_eq_div_iff hl.ne' hp.ne']
  have hEq : (slice L E).card * P = (slice P E).card * L := by
    rw [slice_card_scale hP hE hPL,mul_assoc,Nat.div_mul_cancel hPL]
  exact_mod_cast hEq

theorem fraction_period_independent {E : ℕ → Prop} {P L : ℕ}
    (hP : 0 < P) (hL : 0 < L) (hEP : RPeriodic P E) (hEL : RPeriodic L E) :
    fraction L E = fraction P E :=
  (fraction_scale hL (Nat.mul_pos hP hL) hEL (dvd_mul_left _ _)).symm.trans
    (fraction_scale hP (Nat.mul_pos hP hL) hEP (dvd_mul_right _ _))

theorem coprime_slice_card {E F : ℕ → Prop} {P R : ℕ} (hP : 0 < P) (hR : 0 < R)
    (hE : RPeriodic P E) (hF : RPeriodic R F) (hC : Nat.Coprime P R) :
    (slice (P*R) (fun n => E n ∧ F n)).card = (slice P E).card * (slice R F).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_nbij (fun n => (n%P,n%R)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨_,hen,hfn⟩ := mem_slice.mp hn
    exact Finset.mem_product.mpr
      ⟨mem_slice.mpr ⟨Nat.mod_lt _ hP,(hE _).mpr hen⟩,
        mem_slice.mpr ⟨Nat.mod_lt _ hR,(hF _).mpr hfn⟩⟩
  · intro n hn m hm hh
    have hp : n ≡ m [MOD P] := congrArg Prod.fst hh
    have hr : n ≡ m [MOD R] := congrArg Prod.snd hh
    have h := Nat.mod_lcm hp hr
    rw [hC.lcm_eq_mul] at h
    exact h.eq_of_lt_of_lt (mem_slice.mp hn).1 (mem_slice.mp hm).1
  · rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hEx⟩,hy,hFy⟩ := show (x < P ∧ E x) ∧ (y < R ∧ F y) from
      ⟨mem_slice.mp (Finset.mem_product.mp hxy).1, mem_slice.mp (Finset.mem_product.mp hxy).2⟩
    let c := Nat.chineseRemainder hC x y
    have hcx : (c : ℕ) % P = x := (show (c : ℕ) % P = x % P from c.property.1).trans (Nat.mod_eq_of_lt hx)
    have hcy : (c : ℕ) % R = y := (show (c : ℕ) % R = y % R from c.property.2).trans (Nat.mod_eq_of_lt hy)
    exact ⟨c,mem_slice.mpr
      ⟨Nat.chineseRemainder_lt_mul hC _ _ hP.ne' hR.ne',
        (hE c).mp (hcx.symm ▸ hEx),(hF c).mp (hcy.symm ▸ hFy)⟩,Prod.ext hcx hcy⟩

theorem coprime_fraction_union {E F : ℕ → Prop} {P R : ℕ}
    (hP : 0 < P) (hR : 0 < R) (hE : RPeriodic P E) (hF : RPeriodic R F) (hC : Nat.Coprime P R) :
    fraction (P*R) (fun n => E n ∨ F n) =
      fraction P E + (1-fraction P E)*fraction R F := by
  classical
  have hU : slice (P*R) (fun n => E n ∨ F n) = slice (P*R) E ∪ slice (P*R) F := by
    ext n
    simp only [mem_slice,Finset.mem_union]
    tauto
  have hI : slice (P*R) (fun n => E n ∧ F n) = slice (P*R) E ∩ slice (P*R) F := by
    ext n
    simp only [mem_slice,Finset.mem_inter]
    tauto
  have hI' := coprime_slice_card hP hR hE hF hC
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hPR : 0 < P*R := Nat.mul_pos hP hR
  have hI'' : fraction (P*R) (fun n => E n ∧ F n) = fraction P E * fraction R F := by
    unfold fraction
    rw [hI',Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
  have hCnt := Finset.card_union_add_card_inter (slice (P*R) E) (slice (P*R) F)
  rw [← hU,← hI] at hCnt
  have hCnt' : ((slice (P*R) (fun n => E n ∨ F n)).card : ℝ) +
       (slice (P*R) (fun n => E n ∧ F n)).card =
        (slice (P*R) E).card + (slice (P*R) F).card := by exact_mod_cast hCnt
  have hD : fraction (P*R) (fun n => E n ∨ F n) + fraction (P*R) (fun n => E n ∧ F n) =
    fraction (P*R) E + fraction (P*R) F := by
    unfold fraction
    rw [← add_div,← add_div,hCnt']
  rw [hI'',fraction_scale hP hPR hE (dvd_mul_right _ _),
    fraction_scale hR hPR hF (dvd_mul_left _ _)] at hD
  linarith


def rowsEvent (q a : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ i ∈ S, n ≡ a i [MOD q i]

def rowsPeriod (q : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∏ i ∈ S, q i

noncomputable def rowsFraction (q a : ℕ → ℕ) (S : Finset ℕ) : ℝ :=
  fraction (rowsPeriod q S) (rowsEvent q a S)

theorem rowsPeriod_pos (q : ℕ → ℕ) (S : Finset ℕ) (hq : ∀ i, 0 < q i) :
    0 < rowsPeriod q S := Finset.prod_pos fun i _ => hq i

theorem rowsEvent_periodic (q a : ℕ → ℕ) (S : Finset ℕ) (L : ℕ)
    (hD : ∀ i ∈ S, q i ∣ L) : RPeriodic L (rowsEvent q a S) := by
  intro n
  have h : n % L ≡ n [MOD L] := by simp [Nat.ModEq]
  constructor
  · rintro ⟨i,hi,hn⟩
    exact ⟨i,hi,(h.of_dvd (hD i hi)).symm.trans hn⟩
  · rintro ⟨i,hi,hn⟩
    exact ⟨i,hi,(h.of_dvd (hD i hi)).trans hn⟩

theorem rowsFraction_common_period (q a : ℕ → ℕ) (S : Finset ℕ) (L : ℕ)
    (hq : ∀ i, 0 < q i) (hL : 0 < L) (hD : ∀ i ∈ S, q i ∣ L) :
    fraction L (rowsEvent q a S) = rowsFraction q a S :=
  fraction_period_independent (rowsPeriod_pos q S hq) hL
    (rowsEvent_periodic q a S _ fun _ hi => Finset.dvd_prod_of_mem q hi)
    (rowsEvent_periodic q a S L hD)

theorem rowsFraction_union_coprime (q a : ℕ → ℕ) (S T : Finset ℕ)
    (hq : ∀ i, 0 < q i) (hC : Nat.Coprime (rowsPeriod q S) (rowsPeriod q T)) :
    rowsFraction q a (S∪T) = rowsFraction q a S + (1-rowsFraction q a S)*rowsFraction q a T := by
  classical
  have hs := rowsPeriod_pos q S hq
  have ht := rowsPeriod_pos q T hq
  have he : rowsEvent q a (S∪T) = fun n => rowsEvent q a S n ∨ rowsEvent q a T n := by
    funext n
    apply propext
    simp only [rowsEvent,Finset.mem_union]
    constructor
    · rintro ⟨i,hi|hi,h⟩
      · exact Or.inl ⟨i,hi,h⟩
      · exact Or.inr ⟨i,hi,h⟩
    · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
      · exact ⟨i,Or.inl hi,h⟩
      · exact ⟨i,Or.inr hi,h⟩
  rw [← rowsFraction_common_period q a (S∪T) _ hq (Nat.mul_pos hs ht) ?_,he]
  · exact coprime_fraction_union hs ht
      (rowsEvent_periodic q a S _ fun _ hi => Finset.dvd_prod_of_mem q hi)
      (rowsEvent_periodic q a T _ fun i hi => Finset.dvd_prod_of_mem q hi) hC
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact (Finset.dvd_prod_of_mem q h).trans (dvd_mul_right _ _)
    · exact (Finset.dvd_prod_of_mem q h).trans (dvd_mul_left _ _)

def finiteFractions (q a : ℕ → ℕ) (I : Set ℕ) : Set ℝ :=
  {b | ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ I ∧ rowsFraction q a S = b}

noncomputable def footSup (q a : ℕ → ℕ) (I : Set ℕ) : ℝ := sSup (finiteFractions q a I)

theorem finiteFractions_nonempty (q a : ℕ → ℕ) (I : Set ℕ) :
    (finiteFractions q a I).Nonempty :=
  ⟨rowsFraction q a ∅,∅, by simp, rfl⟩

theorem finiteFractions_bdd (q a : ℕ → ℕ) (I : Set ℕ) :
    BddAbove (finiteFractions q a I) := by
  refine ⟨1,?_⟩
  rintro x ⟨S,_,rfl⟩
  exact fraction_le_one _ _

theorem rowsFraction_le_sup (q a : ℕ → ℕ) (I : Set ℕ) (S : Finset ℕ)
    (hSI : (↑S : Set ℕ) ⊆ I) : rowsFraction q a S ≤ footSup q a I :=
  le_csSup (finiteFractions_bdd q a I) ⟨S,hSI,rfl⟩

theorem rowsFraction_approx_sup (q a : ℕ → ℕ) (I : Set ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ I ∧ footSup q a I - η < rowsFraction q a S := by
  have h : footSup q a I - η < footSup q a I := sub_lt_self _ hη
  obtain ⟨b,⟨S,hS,rfl⟩,hB⟩ := exists_lt_of_lt_csSup (finiteFractions_nonempty q a I) h
  exact ⟨S,hS,hB⟩

def Rough (y m : ℕ) : Prop := ∀ p, p.Prime → p ≤ y → ¬ p ∣ m

theorem coprime_of_rough {P m y : ℕ} (hP : 0 < P) (hPy : P ≤ y) (hm : Rough y m) :
    Nat.Coprime P m := by
  by_contra! hc
  obtain ⟨p,hp,hpP,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact hm p hp ((Nat.le_of_dvd hP hpP).trans hPy) hpm

/-- Exact finite coprime-tail inequality against the supremum of the given
countable family's finite footprints. -/
theorem rowsFraction_rough_ineq (q a : ℕ → ℕ) (I : Set ℕ) (S T : Finset ℕ)
    (hq : ∀ i, 0 < q i) (hS : (↑S : Set ℕ) ⊆ I) (hT : (↑T : Set ℕ) ⊆ I)
    (hr : ∀ i ∈ T, Rough (rowsPeriod q S) (q i)) :
    (1-rowsFraction q a S)*rowsFraction q a T ≤ footSup q a I - rowsFraction q a S := by
  have hc : Nat.Coprime (rowsPeriod q S) (rowsPeriod q T) :=
    Nat.Coprime.prod_right fun i hi =>
      coprime_of_rough (rowsPeriod_pos q S hq) le_rfl (hr i hi)
  have hle := rowsFraction_le_sup q a I (S∪T) (by simpa using Set.union_subset hS hT)
  rw [rowsFraction_union_coprime q a S T hq hc] at hle
  linarith

/-- For β < 1, all finite unions of sufficiently rough rows have uniformly
small footprints. No p-adic product or zero–one theorem enters. -/
theorem finite_rough_footprints_small (q a : ℕ → ℕ) (I : Set ℕ)
    (hq : ∀ i, 0 < q i) (hβ : footSup q a I < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℕ, 2 ≤ y ∧ ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ I →
      (∀ i ∈ T, Rough y (q i)) → rowsFraction q a T < ε := by
  let β := footSup q a I
  let η := ε*(1-β)
  have h1 : 0 < 1-β := by dsimp [β]; linarith
  have hη : 0 < η := mul_pos hε h1
  obtain ⟨S,hS,hNear⟩ := rowsFraction_approx_sup q a I η hη
  refine ⟨max 2 (rowsPeriod q S),le_max_left ..,?_⟩
  intro T hT hR
  have hR' : ∀ i ∈ T, Rough (rowsPeriod q S) (q i) :=
    fun i hi p hp hp' => hR i hi p hp (hp'.trans (le_max_right ..))
  have hIneq := rowsFraction_rough_ineq q a I S T hq hS hT hR'
  have hSβ := rowsFraction_le_sup q a I S hS
  have hT0 : 0 ≤ rowsFraction q a T := fraction_nonneg _ _
  have hM : (1-β)*rowsFraction q a T ≤ (1-rowsFraction q a S)*rowsFraction q a T :=
    mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) hT0
  have hStrict : (1-β)*rowsFraction q a T < ε*(1-β) :=
    hM.trans_lt (hIneq.trans_lt (by dsimp [η,β] at *; linarith))
  exact (mul_lt_mul_iff_right₀ h1).mp (by simpa [mul_comm] using hStrict)

/-- The supremum for the entire rough subfamily tends to zero in the
quantitative epsilon sense. -/
theorem rough_sup_small (q a : ℕ → ℕ) (I : Set ℕ) (hq : ∀ i, 0 < q i)
    (hβ : footSup q a I < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℕ, 2 ≤ y ∧ footSup q a {i ∈ I | Rough y (q i)} < ε := by
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨y,hy,h⟩ := finite_rough_footprints_small q a I hq hβ (ε/2) hhalf
  refine ⟨y,hy,lt_of_le_of_lt ?_ (show ε/2 < ε by linarith)⟩
  apply csSup_le (finiteFractions_nonempty ..)
  rintro b ⟨T,hT,rfl⟩
  exact (h T (fun i hi => (hT hi).1) (fun i hi => (hT hi).2)).le


noncomputable def deletedBy (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter fun n => ∃ i ∈ I, Eligible (q i) (a i) n

theorem mem_deletedBy {q a : ℕ → ℕ} {I : Set ℕ} {X n : ℕ} :
    n ∈ deletedBy q a I X ↔ (1 ≤ n ∧ n ≤ X) ∧ ∃ i ∈ I, Eligible (q i) (a i) n := by
  classical
  simp [deletedBy]

/-- A fixed cutoff of a countable delayed union is witnessed exactly by a
finite subfamily. This does not assume different moduli or different pairs. -/
theorem deletedBy_finite_witness (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ) :
    ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ I ∧ deletedBy q a (↑T : Set ℕ) X = deletedBy q a I X := by
  classical
  let f (n : {n // n ∈ deletedBy q a I X}) : ℕ :=
    Classical.choose (mem_deletedBy.mp n.property).2
  have hf (n : {n // n ∈ deletedBy q a I X}) : f n ∈ I ∧ Eligible (q (f n)) (a (f n)) n :=
    Classical.choose_spec (mem_deletedBy.mp n.property).2
  let T := (deletedBy q a I X).attach.image f
  have hT : (↑T : Set ℕ) ⊆ I := by
    intro i hi
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hi
    exact (hf n).1
  refine ⟨T,hT,?_⟩
  ext n
  constructor
  · intro hn
    obtain ⟨hc,i,hi,he⟩ := mem_deletedBy.mp hn
    exact mem_deletedBy.mpr ⟨hc,i,hT hi,he⟩
  · intro hn
    let x : {n // n ∈ deletedBy q a I X} := ⟨n,hn⟩
    have hx : f x ∈ T := Finset.mem_image.mpr ⟨x,Finset.mem_attach _ _,rfl⟩
    exact mem_deletedBy.mpr ⟨(mem_deletedBy.mp hn).1, f x, hx,(hf x).2⟩

end EarlierGCD

#print axioms EarlierGCD.coprime_slice_card
#print axioms EarlierGCD.coprime_fraction_union
#print axioms EarlierGCD.rowsFraction_rough_ineq
#print axioms EarlierGCD.finite_rough_footprints_small
#print axioms EarlierGCD.rough_sup_small
#print axioms EarlierGCD.deletedBy_finite_witness
