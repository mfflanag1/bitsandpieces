import Rules

namespace FanoutLattice
open Function
open scoped Classical
variable {R L : Type*} [Fintype R] [DecidableEq R] [Fintype L] [Lattice L] [BoundedOrder L]

noncomputable def prefixSet (ord : Fin (Fintype.card R) ≃ R) (k : ℕ) : Finset R :=
  Finset.univ.filter (fun r => (ord.symm r).val<k)

theorem mem_prefix (ord : Fin (Fintype.card R) ≃ R) (k : ℕ) (r : R) :
    r∈prefixSet ord k ↔ (ord.symm r).val<k := by simp [prefixSet]

def GoodOrder (E : Set (Rule R)) (ord : Fin (Fintype.card R) ≃ R) : Prop :=
  ∀ r∈E, ∃ a∈r.tail, (ord.symm a).val<(ord.symm r.pivot).val

theorem goodOrder_iff_prefix (E : Set (Rule R)) (ord : Fin (Fintype.card R) ≃ R) :
    GoodOrder E ord ↔ ∀ i : Fin (Fintype.card R+1), Allows E (prefixSet ord i.val) := by
  constructor
  · intro h i r hr hp
    obtain ⟨a,ha,hbefore⟩ := h r hr
    exact ⟨a,ha,(mem_prefix _ _ _).mpr (hbefore.trans ((mem_prefix _ _ _).mp hp))⟩
  · intro h r hr
    let rank := (ord.symm r.pivot).val
    let i : Fin (Fintype.card R+1) := ⟨rank+1,by have := (ord.symm r.pivot).isLt; omega⟩
    have hIn : r.pivot∈prefixSet ord i.val := (mem_prefix _ _ _).mpr (Nat.lt_succ_self rank)
    obtain ⟨a,ha,haI⟩ := h i r hr hIn
    have hlt := (mem_prefix _ _ _).mp haI
    have hNe : (ord.symm a).val ≠ rank := by
      intro he
      have hP : a=r.pivot := ord.symm.injective (Fin.ext he)
      exact r.pivot_not_tail (hP ▸ ha)
    refine ⟨a,ha,?_⟩
    change (ord.symm a).val < i.val at hlt
    change (ord.symm a).val < rank
    change (ord.symm a).val < rank+1 at hlt
    omega

theorem nat_gap {n : ℕ} {a : Fin n → ℕ} (h : StrictMono a) (i j : Fin n) (hij : i ≤ j) :
    a i + (j.val-i.val)  ≤  a j := by
  suffices g : ∀ k (hk : k<n), i.val ≤ k → a i+(k-i.val) ≤ a ⟨k,hk⟩ from g j.val j.isLt hij
  intro k
  induction k with
  | zero =>
    intro hk hi
    have he : i=⟨0,hk⟩ := Fin.ext (show i.val=0 from by omega)
    simpa [he]
  | succ k ih =>
    intro hk hi
    by_cases he : i.val=k+1
    · have he' : i=⟨k+1,hk⟩ := Fin.ext he
      simp [he']
    · have hPrev : k<n := by omega
      have hStep : a ⟨k,hPrev⟩ < a ⟨k+1,hk⟩ := h (by show k<k+1; omega)
      have hIH := ih hPrev (by omega)
      have h1 : k+1-i.val = k-i.val+1 := by omega
      rw [h1]
      omega

def HasChainSteps (L : Type*) [Lattice L] (n : ℕ) : Prop :=
  ∃ f : Fin (n+1) → L, StrictMono f

theorem code_subset_strict (F : JoinRepresentation L R) {x y : L} (h : x<y) :
    F.code x ⊂ F.code y := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨(F.order_iff x y).mpr h.le,fun he => ?_⟩
  exact h.not_ge ((F.order_iff y x).mp (he ▸ Finset.Subset.refl _))

theorem chain_steps_le_coordinates (F : JoinRepresentation L R) {n : ℕ} (hChain : HasChainSteps L n) :
    n ≤ Fintype.card R := by
  obtain ⟨f,hf⟩ := hChain
  let a := fun i => (F.code (f i)).card
  have hm : StrictMono a := fun _ _ h => Finset.card_lt_card (code_subset_strict F (hf h))
  have hg := nat_gap hm (0 : Fin (n+1)) (Fin.last n) (Fin.zero_le _)
  have hU : a (Fin.last n) ≤ Fintype.card R := Finset.card_le_univ _
  simp only [Fin.val_zero,Fin.val_last,Nat.sub_zero] at hg
  omega

theorem goodOrder_chain (F : JoinRepresentation L R) (E : Set (Rule R))
    (hRange : HasFanoutRange F E) (ord : Fin (Fintype.card R) ≃ R) (hOrd : GoodOrder E ord) :
    HasChainSteps L (Fintype.card R) := by
  classical
  have hPref := (goodOrder_iff_prefix E ord).mp hOrd
  have he (i : Fin (Fintype.card R+1)) : ∃ x, F.code x = prefixSet ord i.val :=
    (hRange _).mp (hPref i)
  choose f hf using he
  refine ⟨f,fun i j hij => ?_⟩
  refine lt_of_le_of_ne ((F.order_iff _ _).mp (fun r hr => ?_)) (fun hbad => ?_)
  · rw [hf] at hr ⊢
    exact (mem_prefix _ _ _).mpr (((mem_prefix _ _ _).mp hr).trans hij)
  · have hi : i.val < Fintype.card R := lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
    let r := ord ⟨i.val,hi⟩
    have hRank : (ord.symm r).val=i.val := by simp [r]
    have hr : r∈prefixSet ord j.val := (mem_prefix _ _ _).mpr (hRank ▸ hij)
    rw [←hf j,←hbad,hf i] at hr
    have hh := (mem_prefix ord i.val r).mp hr
    rw [hRank] at hh
    exact (Nat.lt_irrefl i.val) hh

theorem full_chain_goodOrder (F : JoinRepresentation L R) (E : Set (Rule R))
    (hRange : HasFanoutRange F E) (hChain : HasChainSteps L (Fintype.card R)) :
    ∃ ord, GoodOrder E ord := by
  classical
  let N := Fintype.card R
  obtain ⟨f,hf⟩ := hChain
  let X := fun i => F.code (f i)
  let a := fun i => (X i).card
  have hm : StrictMono a := fun _ _ h => Finset.card_lt_card (code_subset_strict F (hf h))
  have hMono : Monotone X := fun i j hij => (F.order_iff _ _).mpr (hf.monotone hij)
  have hCard (i : Fin (N+1)) : a i=i.val := by
    have hl := nat_gap hm (0 : Fin (N+1)) i (Fin.zero_le _)
    have hu := nat_gap hm i (Fin.last N) (by show i.val ≤ N; omega)
    have hU : a (Fin.last N) ≤ N := Finset.card_le_univ _
    simp only [Fin.val_zero,Nat.sub_zero] at hl
    simp only [Fin.val_last] at hu
    have hlt := i.isLt
    omega
  have hSingleton (i : Fin N) : ∃ r, X i.succ \ X i.castSucc = {r} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset (hMono (by show i.val ≤ i.val+1; omega))]
    exact show a i.succ-a i.castSucc=1 from by rw [hCard,hCard]; simp
  choose q hq using hSingleton
  have hIn (i : Fin N) : q i∈X i.succ := by
    have he : q i∈ X i.succ \ X i.castSucc := hq i ▸ Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp he).1
  have hOut (i : Fin N) : q i∉X i.castSucc := by
    have he : q i∈ X i.succ \ X i.castSucc := hq i ▸ Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp he).2
  have hInj : Injective q := by
    have hNe (i j : Fin N) (hij : i < j) : q i ≠ q j := by
      intro he
      have hh : i.succ  ≤  j.castSucc := hij
      exact hOut j (he ▸ hMono hh (hIn i))
    intro i j he
    rcases lt_trichotomy i j with (hlt|hr|hgt)
    · exact (hNe i j hlt he).elim
    · exact hr
    · exact (hNe j i hgt he.symm).elim
  let ord : Fin N ≃ R := Equiv.ofBijective q
    ((Fintype.bijective_iff_injective_and_card q).mpr ⟨hInj,by simp [N]⟩)
  refine ⟨ord,(goodOrder_iff_prefix E ord).mpr (fun i => ?_)⟩
  have he : X i=prefixSet ord i.val := by
    ext r
    let j := ord.symm r
    have hR : q j=r := ord.apply_symm_apply _
    rw [mem_prefix]
    change r∈X i ↔ j.val < i.val
    constructor
    · intro hr
      by_contra hn
      have hLe : i ≤ j.castSucc := by show i.val ≤ j.val; omega
      exact hOut j (hR.symm ▸ hMono hLe hr)
    · intro hj
      have hLe : j.succ ≤ i := by show j.val+1 ≤ i.val; omega
      exact hR ▸ hMono hLe (hIn j)
  exact (hRange _).mpr ⟨f i,he⟩

theorem goodOrder_iff_full_chain (F : JoinRepresentation L R) (E : Set (Rule R))
    (hRange : HasFanoutRange F E) :
    (∃ ord, GoodOrder E ord) ↔ HasChainSteps L (Fintype.card R) :=
  ⟨fun ⟨ord,h⟩ => goodOrder_chain F E hRange ord h,full_chain_goodOrder F E hRange⟩

theorem good_fanout_forces_minimum (F : JoinRepresentation L R) (E : Set (Rule R))
    (hRange : HasFanoutRange F E) (hGood : ∃ ord, GoodOrder E ord) :
    Fintype.card R = Fintype.card (MI L) := by
  exact le_antisymm (chain_steps_le_coordinates canonicalRep ((goodOrder_iff_full_chain F E hRange).mp hGood))
    F.minimal_coordinate_count

theorem canonical_good_iff_max_chain :
    (∃ ord, GoodOrder (ValidRules (fun X => ∃ x : L, canonical x=X)) ord) ↔
      HasChainSteps L (Fintype.card (MI L)) :=
  goodOrder_iff_full_chain canonicalRep _ canonical_is_fanout

end FanoutLattice
#print axioms FanoutLattice.goodOrder_iff_full_chain
#print axioms FanoutLattice.good_fanout_forces_minimum
#print axioms FanoutLattice.canonical_good_iff_max_chain
