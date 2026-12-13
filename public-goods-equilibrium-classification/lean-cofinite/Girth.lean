import Graph

namespace CofiniteGoods
open Function
open scoped Classical
variable {V : Type*}

structure SimpleChain (G : SimpleGraph V) (n : ℕ) where
  vertex : Fin n → V
  oneToOne : Injective vertex
  consecutive : ∀ (i : ℕ) (h : i+1<n), G.Adj (vertex ⟨i,by omega⟩) (vertex ⟨i+1,h⟩)

structure SimpleCycle (G : SimpleGraph V) (n : ℕ) extends SimpleChain G n where
  length_ge : 3 ≤ n
  closing : G.Adj (vertex ⟨n-1,by omega⟩) (vertex ⟨0,by omega⟩)

def GirthAtLeast (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ n, Nonempty (SimpleCycle G n) → g ≤ n

def MinDegreeTwo (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

def induced (G : SimpleGraph V) (p : V → Prop) : SimpleGraph {v // p v} :=
  ⟨fun v w => G.Adj v.1 w.1,fun _ _ h => G.symm h,fun v => G.loopless v.1⟩

def SimpleChain.snoc {G : SimpleGraph V} {n : ℕ} (P : SimpleChain G n)
    (hn : 0<n) (z : V) (hz : ∀ i, P.vertex i ≠ z)
    (hedge : G.Adj (P.vertex ⟨n-1,by omega⟩) z) : SimpleChain G (n+1) where
  vertex := Fin.lastCases z P.vertex
  oneToOne := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · intro y
      refine Fin.lastCases ?_ (fun j => ?_) y
      · intro; rfl
      · intro he
        exact (hz j (by simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using he.symm)).elim
    · intro y
      refine Fin.lastCases ?_ (fun j => ?_) y
      · intro he
        exact (hz i (by simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using he)).elim
      · intro he
        exact congrArg Fin.castSucc (P.oneToOne (by simpa only [Fin.lastCases_castSucc] using he))
  consecutive := by
    intro i hi
    by_cases hir : i+1<n
    · change G.Adj (Fin.lastCases z P.vertex (Fin.castSucc ⟨i,by omega⟩))
        (Fin.lastCases z P.vertex (Fin.castSucc ⟨i+1,hir⟩))
      simpa only [Fin.lastCases_castSucc] using P.consecutive i hir
    · have hEq : i=n-1 := by omega
      subst i
      have he : (⟨n-1+1,hi⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by simp; omega)
      rw [he,Fin.lastCases_last]
      change G.Adj (Fin.lastCases z P.vertex (Fin.castSucc ⟨n-1,by omega⟩)) z
      simpa only [Fin.lastCases_castSucc] using hedge

def SimpleChain.suffixCycle {G : SimpleGraph V} {n : ℕ} (P : SimpleChain G n)
    (j : Fin n) (hj : j.val+2<n)
    (hedge : G.Adj (P.vertex ⟨n-1,by omega⟩) (P.vertex j)) :
    SimpleCycle G (n-j.val) where
  vertex i := P.vertex ⟨j.val+i.val,by omega⟩
  oneToOne := by
    intro i k h
    apply Fin.ext
    have hVal := congrArg Fin.val (P.oneToOne h)
    change j.val+i.val = j.val+k.val at hVal
    omega
  consecutive := by
    intro i hi
    exact P.consecutive (j.val+i) (by omega)
  length_ge := by omega
  closing := by
    have h1 : (⟨j.val+(n-j.val-1),by omega⟩ : Fin n) = ⟨n-1,by omega⟩ := Fin.ext (by dsimp; omega)
    have h0 : (⟨j.val+0,by omega⟩ : Fin n) = j := Fin.ext (by simp)
    simpa only [h0,h1] using hedge

theorem simple_cycle_of_min_degree_two [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hd : MinDegreeTwo G) : ∃ n, Nonempty (SimpleCycle G n) := by
  classical
  let card := Fintype.card V
  let f := fun n => Nonempty (SimpleChain G n)
  have hsmall : ∀ n, f n → n ≤ card := by
    intro n hn
    obtain ⟨P⟩ := hn
    simpa [card] using Fintype.card_le_of_injective P.vertex P.oneToOne
  obtain ⟨v⟩ := ‹Nonempty V›
  have hOne : f 1 := ⟨⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _,fun i hi => by omega⟩⟩
  let n := Nat.findGreatest f card
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 1)
    (Nat.le_findGreatest (hsmall 1 hOne) hOne)
  obtain ⟨P⟩ := Nat.findGreatest_spec (hsmall 1 hOne) hOne
  let last : Fin n := ⟨n-1,by omega⟩
  have hall (z : V) (he : G.Adj (P.vertex last) z) : ∃ j, P.vertex j = z := by
    by_contra hh
    push Not at hh
    have hNew : f (n+1) := ⟨P.snoc hn z hh he⟩
    have hN := Nat.le_findGreatest (hsmall _ hNew) hNew
    change n+1 ≤ n at hN
    omega
  obtain ⟨a,b,hab,ha,hb⟩ := hd (P.vertex last)
  obtain ⟨ia,hea⟩ := hall a ha
  obtain ⟨ib,heb⟩ := hall b hb
  have hA : ia.val ≠ n-1 := by
    intro he
    have hL : ia = last := Fin.ext he
    rw [←hea,hL] at ha
    exact G.loopless _ ha
  have hB : ib.val ≠ n-1 := by
    intro he
    have hL : ib = last := Fin.ext he
    rw [←heb,hL] at hb
    exact G.loopless _ hb
  have hNe : ia.val ≠ ib.val := fun hh => hab (hea.symm.trans ((congrArg P.vertex (Fin.ext hh)).trans heb))
  by_cases hia : ia.val+2<n
  · exact ⟨n-ia.val,⟨P.suffixCycle ia hia (hea ▸ ha)⟩⟩
  · have hiB : ib.val+2<n := by have hIa := ia.isLt; have hIb := ib.isLt; omega
    exact ⟨n-ib.val,⟨P.suffixCycle ib hiB (heb ▸ hb)⟩⟩

theorem induced_card_ge_girth [Fintype V] (G : SimpleGraph V) (S : Finset V) [DecidableEq V]
    (hne : S.Nonempty) (hd : MinDegreeTwo (induced G (fun v => v ∈ S)))
    (g : ℕ) (hg : GirthAtLeast G g) : g ≤ S.card := by
  classical
  letI : Nonempty {v // v ∈ S} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  obtain ⟨n,⟨C⟩⟩ := simple_cycle_of_min_degree_two (induced G (fun v => v ∈ S)) hd
  let C' : SimpleCycle G n :=
    ⟨⟨fun i => (C.vertex i).1, Subtype.val_injective.comp C.oneToOne, C.consecutive⟩,
      C.length_ge,C.closing⟩
  have hs := Fintype.card_le_of_injective C.vertex C.oneToOne
  exact (hg n ⟨C'⟩).trans (by simpa using hs)

end CofiniteGoods
#print axioms CofiniteGoods.simple_cycle_of_min_degree_two
#print axioms CofiniteGoods.induced_card_ge_girth
