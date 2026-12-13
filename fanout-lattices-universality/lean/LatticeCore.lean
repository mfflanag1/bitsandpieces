import Mathlib.Tactic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Lattice.Fold

namespace FanoutLattice
open Function
open scoped Classical

variable {L R : Type*} [Fintype L] [Lattice L] [BoundedOrder L]

/-- Non-top meet-irreducibles of a finite lattice, expressed by their
least strict upper bound (equivalently their unique cover). -/
def HasLeastStrictUpper (m : L) : Prop := ∃ c, m<c ∧ ∀ z, m<z → c≤z

def IsMeetIrred (m : L) : Prop := m≠⊤ ∧ ∀ x y, x⊓y=m → x=m ∨ y=m

theorem meetIrred_iff_leastStrictUpper (m : L) : IsMeetIrred m ↔ HasLeastStrictUpper m := by
  classical
  constructor
  · rintro ⟨hTop,hIr⟩
    let S : Finset L := Finset.univ.filter (fun z => m<z)
    have hm (s : Finset L) (hs : s ⊆ S) : m<s.inf id := by
      induction s using Finset.induction_on with
      | empty => simpa using lt_top_iff_ne_top.mpr hTop
      | insert a s hAs ih =>
        have ha : m<a := (Finset.mem_filter.mp (hs (Finset.mem_insert_self _ _))).2
        have hb := ih (fun z hz => hs (Finset.mem_insert_of_mem hz))
        rw [Finset.inf_insert]
        change m < a⊓s.inf id
        refine lt_of_le_of_ne (le_inf ha.le hb.le) ?_
        intro he
        exact (hIr a (s.inf id) he.symm).elim (fun ha' => ha.ne ha'.symm) (fun hb' => hb.ne hb'.symm)
    refine ⟨S.inf id,hm S (fun _ hz => hz),fun z hz => ?_⟩
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  · rintro ⟨c,hc,hLeast⟩
    refine ⟨ne_of_lt (hc.trans_le le_top),fun x y hxy => ?_⟩
    have hx : m≤x := hxy ▸ inf_le_left
    have hy : m≤y := hxy ▸ inf_le_right
    by_contra h
    push Not at h
    have hcx := hLeast x (lt_of_le_of_ne hx h.1.symm)
    have hcy := hLeast y (lt_of_le_of_ne hy h.2.symm)
    exact hc.not_ge (hxy ▸ le_inf hcx hcy)

abbrev MI (L : Type*) [Lattice L] [BoundedOrder L] := {m : L // HasLeastStrictUpper m}

theorem separation {x y : L} (hxy : ¬x≤y) :
    ∃ m : MI L, y≤m.val ∧ ¬x≤m.val := by
  classical
  let S : Finset L := Finset.univ.filter (fun z => y≤z ∧ ¬x≤z)
  obtain ⟨m,hm⟩ := Finset.exists_maximal (s := S) ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,hxy⟩⟩
  have hMem := (Finset.mem_filter.mp hm.1).2
  have hAbove (z : L) (hz : m<z) : x≤z := by
    by_contra hn
    have he : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMem.1.trans hz.le,hn⟩
    exact hz.not_ge (hm.2 he hz.le)
  have hc : m<m⊔x := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    exact hMem.2 (he ▸ le_sup_right)
  exact ⟨⟨m,m⊔x,hc,fun z hz => sup_le hz.le (hAbove z hz)⟩,hMem⟩

noncomputable def canonical (x : L) : Finset (MI L) := Finset.univ.filter (fun m => ¬x≤m.val)

theorem canonical_order (x y : L) : canonical x ⊆ canonical y ↔ x≤y := by
  classical
  constructor
  · intro h
    by_contra hh
    obtain ⟨m,hy,hx⟩ := separation hh
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))).2 hy
  · intro h m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => (Finset.mem_filter.mp hm).2 (h.trans he)⟩

theorem canonical_sup (x y : L) : canonical (x⊔y) = canonical x ∪ canonical y := by
  classical
  ext m
  simp only [canonical,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,sup_le_iff]
  tauto

theorem canonical_bot : canonical (⊥ : L) = ∅ := by
  classical
  ext m
  simp [canonical]

theorem canonical_top : canonical (⊤ : L) = Finset.univ := by
  classical
  ext m
  simp only [canonical,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  have hm := (meetIrred_iff_leastStrictUpper m.val).mpr m.property
  exact fun he => hm.1 (top_unique he)

structure JoinRepresentation (L R : Type*) [Lattice L] [BoundedOrder L] [Fintype R] [DecidableEq R] where
  code : L → Finset R
  order_iff : ∀ x y, code x ⊆ code y ↔ x≤y
  sup_eq : ∀ x y, code (x⊔y) = code x ∪ code y
  bot_eq : code ⊥ = ∅
  top_eq : code ⊤ = Finset.univ

noncomputable def canonicalRep : JoinRepresentation L (MI L) where
  code := canonical
  order_iff := canonical_order
  sup_eq := canonical_sup
  bot_eq := canonical_bot
  top_eq := canonical_top

variable [Fintype R] [DecidableEq R]
namespace JoinRepresentation
variable (F : JoinRepresentation L R)

noncomputable def zeroPoint (r : R) : L :=
  (Finset.univ.filter (fun z => r∉F.code z)).sup id

theorem absent_finite_sup (r : R) (S : Finset L) (h : ∀ z∈S, r∉F.code z) :
    r∉F.code (S.sup id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [F.bot_eq]
  | insert z S hz ih =>
    rw [Finset.sup_insert]
    change r∉F.code (z⊔S.sup id)
    rw [F.sup_eq]
    exact fun he => (Finset.mem_union.mp he).elim (h z (Finset.mem_insert_self _ _))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem absent_iff_zeroPoint (r : R) (x : L) : r∉F.code x ↔ x≤F.zeroPoint r := by
  classical
  constructor
  · intro hx
    exact Finset.le_sup (f := id) (s := Finset.univ.filter (fun z : L => r∉F.code z)) (Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩)
  · intro hx
    have hA := F.absent_finite_sup r (Finset.univ.filter (fun z => r∉F.code z)) (fun z hz => (Finset.mem_filter.mp hz).2)
    exact fun he => hA ((F.order_iff _ _).mpr hx he)

theorem all_essential_coordinates (m : MI L) : ∃ r, F.zeroPoint r=m.val := by
  classical
  obtain ⟨c,hc,hLeast⟩ := m.property
  have hn : ¬ F.code c ⊆ F.code m.val := fun he => hc.not_ge ((F.order_iff _ _).mp he)
  obtain ⟨r,hrC,hrM⟩ := Finset.not_subset.mp hn
  have hLe := (F.absent_iff_zeroPoint r m.val).mp hrM
  refine ⟨r,le_antisymm ?_ hLe⟩
  by_contra h
  have hStrict : m.val < F.zeroPoint r := lt_of_le_of_ne hLe (fun he => h (le_of_eq he.symm))
  have he := (F.absent_iff_zeroPoint r c).mpr (hLeast _ hStrict)
  exact he hrC

include F in
theorem minimal_coordinate_count : Fintype.card (MI L) ≤ Fintype.card R := by
  classical
  choose f hf using F.all_essential_coordinates
  exact Fintype.card_le_of_injective f (fun a b he => Subtype.ext ((hf a).symm.trans ((congrArg F.zeroPoint he).trans (hf b))))

end JoinRepresentation
end FanoutLattice
#print axioms FanoutLattice.separation
#print axioms FanoutLattice.canonicalRep
#print axioms FanoutLattice.JoinRepresentation.minimal_coordinate_count
