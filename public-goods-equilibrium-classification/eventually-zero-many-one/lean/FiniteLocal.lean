import Neutral

namespace FiniteZeroGoods
open CofiniteGoods
open scoped Classical

structure EventuallyZeroTop (T : ℕ → Bool) (r : ℕ) : Prop where
  leading_one : T 0 = true
  last_one : T r = true
  tail : ∀ n>r, T n = false

theorem realize_or (T : ℕ → Bool) (r b k : ℕ) (hb : b≤r) (h : EventuallyZeroTop T r) :
    T (b+(r-b)+k) = false ↔ 0<k := by
  have he : b+(r-b)=r := Nat.add_sub_of_le hb
  rw [he]
  constructor
  · intro ht
    by_contra hk
    have hk0 : k=0 := by omega
    simp [hk0,h.last_one] at ht
  · intro hk
    exact h.tail _ (by omega)

theorem neutralAnti_from_samples (T : ℕ → Bool) (b L : ℕ) (hS : NeutralSamples T b L)
    (h0 : T 0 = true) : T b = false := by
  by_contra he
  have hh : T b=true := by cases hT : T b <;> simp_all
  exact hS.different (hh.trans h0.symm)

def RailEq (T : ℕ → Bool) (b Q : ℕ) (x y : Bool) : Prop :=
  x = T (bonus y Q) ∧ y = T (bonus x b)

theorem complementary_rails (T : ℕ → Bool) (b Q r : ℕ) (h : EventuallyZeroTop T r)
    (hb : T b=false) (hQ : r<Q) (x y : Bool) : RailEq T b Q x y ↔ y = !x := by
  cases x <;> cases y <;> simp [RailEq,bonus,h.leading_one,h.tail Q hQ,hb]

def NeutralModule (T : ℕ → Bool) (b L : ℕ) (s t leaf : Bool) : Prop :=
  leaf = T (bonus t b) ∧ t = T (bonus s b+bonus leaf L)

theorem leading_one_neutral_module (T : ℕ → Bool) (b L : ℕ) (h0 : T 0=true)
    (h : NeutralSamples T b L) (s t leaf : Bool) :
    NeutralModule T b L s t leaf ↔ s=false ∧ t=true ∧ leaf=false := by
  have hb := neutralAnti_from_samples T b L h h0
  have hL : T L=true := h.left.trans h0
  have hR : T (b+L)=true := by rw [Nat.add_comm,h.right,h0]
  cases s <;> cases t <;> cases leaf <;> simp [NeutralModule,bonus,h0,hb,hL,hR]

/-- Extra NOR contribution for difference-closed positive support with
spacing d≥3, unit s/t, unit NOR reader, and d−1 private anti-readers. -/
def SpacedNeutral (T : ℕ → Bool) (d : ℕ) (s t n leaf : Bool) : Prop :=
  n=T (bit s+bit t) ∧ leaf=T (bit t) ∧ t=T (bit s+bit n+bonus leaf (d-1))

theorem spaced_neutral_module (T : ℕ → Bool) (d : ℕ) (hd : 3≤d)
    (h0 : T 0=true) (h1 : T 1=false) (h2 : T 2=false) (hD : T d=true)
    (s t n leaf : Bool) : SpacedNeutral T d s t n leaf ↔ s=false ∧ t=true ∧ n=false ∧ leaf=false := by
  have he : 1+(d-1)=d := by omega
  cases s <;> cases t <;> cases n <;> cases leaf <;>
    simp [SpacedNeutral,bit,bonus,h0,h1,h2,hD,he]

end FiniteZeroGoods
#print axioms FiniteZeroGoods.realize_or
#print axioms FiniteZeroGoods.complementary_rails
#print axioms FiniteZeroGoods.leading_one_neutral_module
#print axioms FiniteZeroGoods.spaced_neutral_module
