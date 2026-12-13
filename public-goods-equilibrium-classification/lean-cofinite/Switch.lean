import Guard
import Girth

namespace CofiniteGoods
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

def switchAdj (G : SimpleGraph V) : V ⊕ Unit → V ⊕ Unit → Prop
  | .inl v,.inl u => G.Adj v u
  | .inl _,.inr _ | .inr _,.inl _ => True
  | .inr _,.inr _ => False

def switchGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ Unit) where
  Adj := switchAdj G
  symm := by
    rintro (v|v) (u|u) h
    · exact G.symm h
    · trivial
    · trivial
    · exact h
  loopless := by
    rintro (v|v)
    · exact G.loopless v
    · exact not_false

def switchWeights (a s : ℕ) : V ⊕ Unit → ℕ
  | .inl _ => a
  | .inr _ => s

noncomputable def activeSet (x : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => x v = true)

theorem switch_data_count (G : SimpleGraph V) (x : V ⊕ Unit → Bool) (a s : ℕ) (v : V) :
    weightedCount (switchGraph G) (switchWeights a s) x (.inl v) =
      a * count G (fun u => x (.inl u)) v + bonus (x (.inr ())) s := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type]
  simp only [switchGraph,switchAdj,switchWeights,true_and,Fintype.sum_unique]
  rw [←Finset.sum_filter]
  simp [count,activeNeighbors,bonus,Nat.mul_comm]

theorem switch_switch_count (G : SimpleGraph V) (x : V ⊕ Unit → Bool) (a s : ℕ) :
    weightedCount (switchGraph G) (switchWeights a s) x (.inr ()) =
      a * (activeSet (fun u => x (.inl u))).card := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type]
  simp only [switchGraph,switchAdj,switchWeights,true_and,false_and,ite_false,Finset.sum_const_zero,add_zero]
  rw [←Finset.sum_filter]
  simp [activeSet,Nat.mul_comm]

theorem induced_min_deg_of_active_count (G : SimpleGraph V) (x : V → Bool)
    (h : ∀ v, x v = true → 2 ≤ count G x v) :
    MinDegreeTwo (induced G (fun v => v ∈ activeSet x)) := by
  classical
  intro v
  have hv : x v.val = true := (Finset.mem_filter.mp v.property).2
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (h v.val hv)
  obtain ⟨ha1,ha2⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb1,hb2⟩ := (Finset.mem_filter.mp hb).2
  exact ⟨⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha2⟩⟩,
    ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb2⟩⟩,
    fun he => hab (congrArg Subtype.val he),ha1,hb1⟩

theorem switch_forced_on (G : SimpleGraph V) (T : ℕ → Bool) (a s z g : ℕ)
    (hzero : T 0 = false) (ha : T a = false) (htail : ∀ n > z, T n = true)
    (hg : GirthAtLeast G g) (hgap : z < a*g)
    (x : V ⊕ Unit → Bool) (hx : WeightedEq (switchGraph G) (switchWeights a s) T x)
    (hn : Nontrivial x) : x (.inr ()) = true := by
  classical
  by_contra ho
  have hOff : x (.inr ()) = false := Bool.eq_false_iff.mpr ho
  let y := fun v : V => x (.inl v)
  have hy : (activeSet y).Nonempty := by
    obtain ⟨u,hu⟩ := hn
    cases u with
    | inl u => exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
    | inr u => cases u; exact (ho hu).elim
  have hm (v : V) (hv : y v = true) : 2 ≤ count G y v := by
    have he := hx (.inl v)
    rw [switch_data_count,hOff] at he
    change y v = T (a * count G y v + 0) at he
    rw [Nat.add_zero,hv] at he
    by_contra hh
    have hK : count G y v ≤ 1 := by omega
    interval_cases count G y v <;> simp [hzero,ha] at he
  have hSize := induced_card_ge_girth G (activeSet y) hy (induced_min_deg_of_active_count G y hm) g hg
  have hTot := hgap.trans_le (Nat.mul_le_mul_left a hSize)
  have he := hx (.inr ())
  rw [switch_switch_count,hOff,htail _ hTot] at he
  contradiction

theorem switch_weighted_forward (G : SimpleGraph V) (T : ℕ → Bool) (a s z g : ℕ)
    (hzero : T 0 = false) (ha : T a = false) (htail : ∀ n > z, T n = true)
    (hg : GirthAtLeast G g) (hgap : z < a*g)
    (hTranslate : ∀ k ≤ 5, T (s+a*k) = basePattern k)
    (hdegree : ∀ x v, count G x v ≤ 5)
    (x : V ⊕ Unit → Bool) (hx : WeightedEq (switchGraph G) (switchWeights a s) T x)
    (hn : Nontrivial x) :
    Equilibrium G basePattern (fun v => x (.inl v)) := by
  have hOn := switch_forced_on G T a s z g hzero ha htail hg hgap x hx hn
  intro v
  have he := hx (.inl v)
  rw [switch_data_count,hOn] at he
  change x (.inl v) = T (a*count G (fun u => x (.inl u)) v+s) at he
  rw [Nat.add_comm,hTranslate _ (hdegree _ _)] at he
  exact he

theorem switch_weighted_reverse (G : SimpleGraph V) (T : ℕ → Bool) (a s z : ℕ)
    (htail : ∀ n > z, T n = true)
    (hTranslate : ∀ k ≤ 5, T (s+a*k) = basePattern k)
    (hdegree : ∀ x v, count G x v ≤ 5)
    (x : V → Bool) (hx : Equilibrium G basePattern x) (hbig : z < a * (activeSet x).card) :
    ∃ y, WeightedEq (switchGraph G) (switchWeights a s) T y ∧ Nontrivial y := by
  let y : V ⊕ Unit → Bool := Sum.elim x (fun _ => true)
  refine ⟨y,?_,⟨.inr (),rfl⟩⟩
  rintro (v|u)
  · rw [switch_data_count]
    change x v = T (a*count G x v+s)
    rw [Nat.add_comm,hTranslate _ (hdegree _ _)]
    exact hx v
  · cases u
    rw [switch_switch_count]
    exact (htail _ hbig).symm

end CofiniteGoods
#print axioms CofiniteGoods.switch_forced_on
#print axioms CofiniteGoods.switch_weighted_forward
#print axioms CofiniteGoods.switch_weighted_reverse
