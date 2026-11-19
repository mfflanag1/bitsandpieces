import Std

/- Mass balance for the two cost bands. g and j are group sizes, s is the
number of XY pairs, l and v are residual private inventories. i rich agents
receive H and f small agents take one foreign residual on H. -/
namespace G3Mixed

def Fits (upper : Bool) (g j s l v i f : Int) : Prop :=
  let c := g+j-s-i
  0 ≤ i ∧ i ≤ g ∧ 0 ≤ c ∧ c ≤ j ∧ 0 ≤ f ∧ f ≤ c ∧ f ≤ l ∧
  if upper then
    i ≤ l-f ∧ l-f ≤ g+i ∧ c-f ≤ v ∧ v ≤ j+c-2*f
  else
    l-f ≤ i ∧ v ≤ c-f

theorem capacity_cover (g j s l v : Int)
    (hg : 0 < g) (hj : 0 < j) (hs : 0 < s) (hh : j ≤ g+j-s)
    (hl : 0 ≤ l) (hl' : l < g+j) (hv : 0 ≤ v) (hv' : v < j)
    (width : l ≤ 2*g ∨ l < 3*g-s) :
    ∃ upper i f, Fits upper g j s l v i f := by
  by_cases small : l ≤ g
  · by_cases low : l+v ≤ g+j-s
    · refine ⟨false, min g (g+j-s-v), 0, ?_⟩
      simp only [Fits, Bool.false_eq_true, if_false]; omega
    · refine ⟨true, min l (g+j-s), 0, ?_⟩
      simp only [Fits, if_true]; omega
  · by_cases few : g+j-s < g
    · refine ⟨true, g+j-s, 0, ?_⟩
      simp only [Fits, if_true]; omega
    · by_cases low : l+v ≤ g+j-s
      · refine ⟨false,g,l-g,?_⟩
        simp only [Fits, Bool.false_eq_true, if_false]; omega
      · refine ⟨true,g,max 0 (max (j-s-v) (l-2*g)),?_⟩
        simp only [Fits, if_true]; omega

/- Normalizing the surviving inventories before the cover lemma. In the
swapped orientation the raw minority inventory has the strict bound 3b-s. -/
theorem orient (a b h x y : Int) 
    (heavy : b < h ∧ h < a+b) (items : 2*(a+b) < h+x+y)
    (tail : (h ≤ a ∧ y < 2*b) ∨ (a < h ∧ y < 3*b))
    (noSeed : a+b-h < y ∧ (a+b-h < x ∨ h < a)) :
    let s := a+b-h
    0 ≤ x-s ∧ 0 < y-s ∧ y-s < 3*b ∧
      (b ≤ y-s → a < h ∧ y-s < 3*b-s) := by
  dsimp; omega

/- If the marked pile sizes vary by one and the j selected shortest piles
include a longer one, at least y seeded piles qualify to hold a mark. -/
theorem marks (h y j short : Int) (hj : h ≥ j) (cut : short < j) :
    y ≤ h+y-short := by omega

/- Literal bundle-table inequalities. A fixed comparison is affine in r, so
a nonpositive slope and a nonpositive value at 2 certify the whole real ray.
One uniform rich item is enough to check newly possible removals after padding:
all further increments cancel from the two loads. -/
inductive Item where | H | X | Y deriving DecidableEq
open Item
abbrev Bundle := List Item

def table (upper rich : Bool) : List Bundle :=
  let c := if rich then X else Y
  if upper then
    [[H,c],[H,c,c],[X,Y],[X,Y,c]] ++ (if rich then [] else [[H,X]])
  else
    [[H],[H,c],[X,Y]] ++ (if rich then [] else [[H,X]])

def affineOK (native : Item) (source target : Bundle) : Bool :=
  let sh := source.length - source.count native
  let th := target.length - target.count native
  decide (sh ≤ th ∧ source.length+sh ≤ target.length+th)

def tableOK : Bool := [false,true].all fun band =>
  [false,true].all fun rich =>
  [false,true].all fun pad =>
    let add := fun (v : Bundle) => if pad then X :: v else v
    let native := if rich then X else Y
    (table band rich).all fun own =>
      (table band true ++ table band false).all fun rival =>
        (add own).all fun item => affineOK native ((add own).erase item) (add rival)

theorem all_table_removals : tableOK = true := by decide

#print axioms all_table_removals
#print axioms capacity_cover
#print axioms orient
#print axioms marks
end G3Mixed
