import Switch
import GuardTransport

namespace CofiniteGoods
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

def copies (G : SimpleGraph V) (I : Type*) : SimpleGraph (I × V) :=
  ⟨fun v u => v.1 = u.1 ∧ G.Adj v.2 u.2,
    fun _ _ h => ⟨h.1.symm,G.symm h.2⟩,fun v h => G.loopless v.2 h.2⟩

theorem copy_count {I : Type*} [Fintype I] (G : SimpleGraph V)
    (x : I × V → Bool) (i : I) (v : V) :
    count (copies G I) x (i,v) = count G (fun u => x (i,u)) v := by
  classical
  let f : V ↪ I × V := ⟨fun u => (i,u),fun _ _ h => congrArg Prod.snd h⟩
  have he : activeNeighbors (copies G I) x (i,v) =
      (activeNeighbors G (fun u => x (i,u)) v).map f := by
    ext w
    rcases w with ⟨j,u⟩
    constructor
    · intro h
      obtain ⟨⟨h1,h2⟩,h3⟩ := (Finset.mem_filter.mp h).2
      change i = j at h1
      subst j
      exact Finset.mem_map.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,h3⟩,rfl⟩
    · intro h
      obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
      dsimp [f] at he
      cases he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨rfl,(Finset.mem_filter.mp hw).2.1⟩,
        (Finset.mem_filter.mp hw).2.2⟩
  rw [count,he,Finset.card_map,count]

theorem active_repeat {I : Type*} [Fintype I] (x : V → Bool) :
    (activeSet (fun v : I × V => x v.2)).card = Fintype.card I * (activeSet x).card := by
  classical
  have he : activeSet (fun v : I × V => x v.2) =
      (Finset.univ : Finset I) ×ˢ activeSet x := by
    ext v
    simp [activeSet]
  rw [he,Finset.card_product,Finset.card_univ]

omit [Fintype V] in
theorem constant_index_in_chain {I : Type*} {G : SimpleGraph V} {n : ℕ}
    (C : SimpleChain (copies G I) n) (h : 0<n) (j : Fin n) :
    (C.vertex j).1 = (C.vertex ⟨0,h⟩).1 := by
  suffices hh : ∀ k (hk : k<n), (C.vertex ⟨k,hk⟩).1 = (C.vertex ⟨0,h⟩).1 from hh j.val j.isLt
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    exact (C.consecutive k hk).1.symm.trans (ih (by omega))

theorem girth_copies {I : Type*} (G : SimpleGraph V) (g : ℕ)
    (hg : GirthAtLeast G g) : GirthAtLeast (copies G I) g := by
  intro n hn
  obtain ⟨C⟩ := hn
  have h : 0<n := by have := C.length_ge; omega
  let C' : SimpleCycle G n :=
    { vertex := fun i => (C.vertex i).2
      oneToOne := by
        intro i j he
        apply C.oneToOne
        exact Prod.ext ((constant_index_in_chain C.toSimpleChain h i).trans
          (constant_index_in_chain C.toSimpleChain h j).symm) he
      consecutive := fun i hi => (C.consecutive i hi).2
      length_ge := C.length_ge
      closing := C.closing.2 }
  exact hg n ⟨C'⟩

theorem shared_switch_reduction_iff [Nonempty V] (G : SimpleGraph V) (T : ℕ → Bool)
    (a s z g : ℕ) (ha0 : 0<a) (hs0 : 0<s)
    (hzero : T 0 = false) (ha : T a = false) (htail : ∀ n > z, T n = true)
    (hg : GirthAtLeast G g) (hgap : z < a*g)
    (hTranslate : ∀ k ≤ 5, T (s+a*k) = basePattern k)
    (hdegree : ∀ x v, count G x v ≤ 5) :
    (∃ x, Equilibrium
      (variableBlowup (switchGraph (copies G (Fin (z+1)))) (switchWeights a s)) T x ∧ Nontrivial x) ↔
    (∃ x, Equilibrium G basePattern x ∧ Nontrivial x) := by
  classical
  let I := Fin (z+1)
  let zero : I := ⟨0,by omega⟩
  have hdeg (x : I × V → Bool) (v : I × V) : count (copies G I) x v ≤ 5 := by
    rcases v with ⟨i,v⟩
    rw [copy_count]
    exact hdegree _ _
  have hp : ∀ v : (I × V) ⊕ Unit, 0 < switchWeights a s v := by
    rintro (v|u) <;> assumption
  rw [variableBlowup_correspondence _ _ _ hp]
  constructor
  · rintro ⟨x,hx,hn⟩
    have he := switch_weighted_forward (copies G I) T a s z g hzero ha htail
      (girth_copies G g hg) hgap hTranslate hdeg x hx hn
    let y := fun v : V => x (.inl (zero,v))
    have hy : Equilibrium G basePattern y := by
      intro v
      have heV := he (zero,v)
      rw [copy_count] at heV
      exact heV
    exact ⟨y,hy,active_if_T0 (by decide) hy⟩
  · rintro ⟨x,hx,hn⟩
    let y := fun v : I × V => x v.2
    have hy : Equilibrium (copies G I) basePattern y := by
      rintro ⟨i,v⟩
      rw [copy_count]
      exact hx v
    have haX : 0 < (activeSet x).card := by
      obtain ⟨v,hv⟩ := hn
      exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
    have hBig : z < a * (activeSet y).card := by
      rw [active_repeat,Fintype.card_fin]
      have hnZ : z+1 ≤ (z+1) * (activeSet x).card := Nat.le_mul_of_pos_right _ haX
      have hProd : (z+1) * (activeSet x).card ≤ a * ((z+1) * (activeSet x).card) :=
        Nat.le_mul_of_pos_left _ ha0
      omega
    exact switch_weighted_reverse (copies G I) T a s z htail hTranslate hdeg y hy hBig

end CofiniteGoods
#print axioms CofiniteGoods.girth_copies
#print axioms CofiniteGoods.shared_switch_reduction_iff
