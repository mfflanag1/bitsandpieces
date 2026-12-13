import Graph

namespace CofiniteGoods

def bit (b : Bool) : ℕ := b.toNat
def PrefixOK (T : ℕ → Bool) : Prop := ∀ k ≤ 5, T k = basePattern k
def count3 (x y z : Bool) : ℕ := bit x + bit y + bit z

/-- Three exposed occurrence states x,y,z and internal states s,t,u. -/
def AMO (T : ℕ → Bool) (x y z s t u : Bool) : Prop :=
  s = T (count3 x y z + bit t) ∧ t = T (bit s + bit u) ∧ u = T (bit t)

theorem amo_table (T : ℕ → Bool) (hT : PrefixOK T) (x y z s t u : Bool) :
    AMO T x y z s t u ↔ s = false ∧ count3 x y z + bit t = 1 ∧ u = !t := by
  cases x <;> cases y <;> cases z <;> cases s <;> cases t <;> cases u <;>
    simp [AMO,count3,bit,hT 0 (by decide),hT 1 (by decide),hT 2 (by decide),
      hT 3 (by decide),hT 4 (by decide),basePattern]

/-- Three exposed occurrence states x,y,z, plus a constant-true neighbor.
Internal states c and its private leaf u. -/
def ORConnector (T : ℕ → Bool) (x y z c u : Bool) : Prop :=
  c = T (count3 x y z + 1 + bit u) ∧ u = T (bit c)

theorem or_table (T : ℕ → Bool) (hT : PrefixOK T) (x y z c u : Bool) :
    ORConnector T x y z c u ↔ c = true ∧ u = false ∧ count3 x y z ≥ 1 := by
  cases x <;> cases y <;> cases z <;> cases c <;> cases u <;>
    simp [ORConnector,count3,bit,hT 0 (by decide),hT 1 (by decide),hT 2 (by decide),
      hT 3 (by decide),hT 4 (by decide),hT 5 (by decide),basePattern]

/-- Input e is the one external neighbor of a. Helpers b,c each have two private leaves. -/
def Pin (T : ℕ → Bool) (e a b c p q r s : Bool) : Prop :=
  a = T (bit b + bit c + bit e) ∧
  b = T (bit a + bit c + bit p + bit q) ∧
  c = T (bit a + bit b + bit r + bit s) ∧
  p = T (bit b) ∧ q = T (bit b) ∧ r = T (bit c) ∧ s = T (bit c)

theorem pin_table (T : ℕ → Bool) (hT : PrefixOK T) (e a b c p q r s : Bool) :
    Pin T e a b c p q r s ↔
      a = true ∧ b = true ∧ c = true ∧ p = false ∧ q = false ∧ r = false ∧ s = false := by
  cases e <;> cases a <;> cases b <;> cases c <;> cases p <;> cases q <;>
    cases r <;> cases s <;>
    simp [Pin,bit,hT 0 (by decide),hT 1 (by decide),hT 2 (by decide),
      hT 3 (by decide),hT 4 (by decide),basePattern]

theorem clause_exactly_one (T : ℕ → Bool) (hT : PrefixOK T) (x y z : Bool) :
    (∃ s t u c w, AMO T x y z s t u ∧ ORConnector T x y z c w) ↔ count3 x y z = 1 := by
  constructor
  · rintro ⟨s,t,u,c,w,hA,hC⟩
    have hA := (amo_table T hT x y z s t u).mp hA
    have hC := (or_table T hT x y z c w).mp hC
    omega
  · intro h
    refine ⟨false,false,true,true,false,?_,?_⟩
    · exact (amo_table T hT ..).mpr ⟨rfl,by simpa [bit] using h,rfl⟩
    · exact (or_table T hT ..).mpr ⟨rfl,rfl,by omega⟩

end CofiniteGoods
#print axioms CofiniteGoods.amo_table
#print axioms CofiniteGoods.or_table
#print axioms CofiniteGoods.pin_table
#print axioms CofiniteGoods.clause_exactly_one
