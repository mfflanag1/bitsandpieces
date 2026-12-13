import Gadgets
import Guard

namespace CofiniteGoods
open scoped Classical BigOperators
variable {U P : Type*} [Fintype U] [Fintype P]

def ringNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val+1=n then ⟨0,by have := i.isLt; omega⟩ else ⟨i.val+1,by have := i.isLt; omega⟩

def ringPrev {n : ℕ} (i : Fin n) : Fin n :=
  if i.val=0 then ⟨n-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩

theorem ringNext_prev {n : ℕ} (i : Fin n) : ringNext (ringPrev i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases hz : i.val=0
  · simp [ringPrev,ringNext,hz,show n-1+1=n by omega]
  · simp [ringPrev,ringNext,hz,show i.val-1+1=i.val by omega,ne_of_lt hi]

theorem ringPrev_next {n : ℕ} (i : Fin n) : ringPrev (ringNext i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases hz : i.val+1=n
  · simp [ringNext,ringPrev,hz,show n-1=i.val by omega]
  · simp [ringNext,ringPrev,hz]

theorem ringNext_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ringNext i ≠ i := by
  intro hh
  have h := congrArg Fin.val hh
  have hi := i.isLt
  unfold ringNext at h
  split at h <;> simp_all <;> omega

theorem ringPrev_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ringPrev i ≠ i := by
  intro hh
  exact ringNext_ne hn i ((congrArg ringNext hh).symm.trans (ringNext_prev i))

theorem ring_neighbors_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ringNext i ≠ ringPrev i := by
  intro hh
  have h := congrArg Fin.val hh
  have hi := i.isLt
  unfold ringNext ringPrev at h
  split at h <;> split at h <;> dsimp at h <;> omega

abbrev PinV (n : ℕ) := Fin n ⊕ ({i : Fin n // i.val ≠ 0} × Bool)

def ring (p : P) (i : Fin n) : U ⊕ (P × PinV n) := .inr (p,.inl i)
def pinLeaf (p : P) (i : {i : Fin n // i.val ≠ 0}) (b : Bool) : U ⊕ (P × PinV n) := .inr (p,.inr (i,b))

def localPinAdj (n : ℕ) : PinV n → PinV n → Prop
  | .inl i,.inl j => ringNext i=j ∨ ringNext j=i
  | .inl i,.inr (j,_) | .inr (j,_),.inl i => i=j.val
  | .inr _,.inr _ => False

def attachAdj (G : SimpleGraph U) (owner : P → U) (n : ℕ) :
    U ⊕ (P × PinV n) → U ⊕ (P × PinV n) → Prop
  | .inl u,.inl v => G.Adj u v
  | .inr (p,.inl i),.inl u | .inl u,.inr (p,.inl i) => i.val=0 ∧ owner p=u
  | .inl _,.inr (_,.inr _) | .inr (_,.inr _),.inl _ => False
  | .inr (p,v),.inr (q,w) => p=q ∧ localPinAdj n v w

def pinAttached (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n) :
    SimpleGraph (U ⊕ (P × PinV n)) where
  Adj := attachAdj G owner n
  symm := by
    rintro (u|⟨p,i|i⟩) (v|⟨q,j|j⟩) h
    · exact G.symm h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact ⟨h.1.symm,h.2⟩
    · exact h
    · exact ⟨h.1.symm,h.2⟩
    · exact ⟨h.1.symm,h.2⟩
  loopless := by
    rintro (u|⟨p,i|i⟩) h
    · exact G.loopless u h
    · exact ringNext_ne hn i (h.2.elim id id)
    · exact h.2

theorem pinLeaf_exact_adj (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (p : P) (i : {i : Fin n // i.val ≠ 0}) (b : Bool) (v : U ⊕ (P × PinV n)) :
    (pinAttached G owner n hn).Adj (pinLeaf p i b) v ↔ v=ring p i.val := by
  rcases v with (v|⟨q,j|j⟩)
  · simp [pinAttached,attachAdj,pinLeaf,ring]
  · simp [pinAttached,attachAdj,pinLeaf,ring,localPinAdj,eq_comm]
  · simp [pinAttached,attachAdj,pinLeaf,ring,localPinAdj]

theorem pinLeaf_count (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (x : U ⊕ (P × PinV n) → Bool) (p : P) (i : {i : Fin n // i.val ≠ 0}) (b : Bool) :
    count (pinAttached G owner n hn) x (pinLeaf p i b) = bit (x (ring p i.val)) := by
  classical
  unfold count activeNeighbors
  simp only [pinLeaf_exact_adj]
  have he : Finset.univ.filter (fun v => v = ring p i.val ∧ x v = true) =
      ({ring p i.val} : Finset (U ⊕ (P × PinV n))).filter (fun v => x v = true) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  rw [he,Finset.filter_singleton]
  cases x (ring p i.val) <;> simp [bit]

theorem pin_ring_count_le_five (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (x : U ⊕ (P × PinV n) → Bool) (p : P) (i : Fin n) :
    count (pinAttached G owner n hn) x (ring p i) ≤ 5 := by
  classical
  let leaves : Finset (U ⊕ (P × PinV n)) :=
    if h : i.val ≠ 0 then {pinLeaf p ⟨i,h⟩ false,pinLeaf p ⟨i,h⟩ true} else ∅
  let B := insert (.inl (owner p)) (insert (ring p (ringNext i)) (insert (ring p (ringPrev i)) leaves))
  have hsub : activeNeighbors (pinAttached G owner n hn) x (ring p i) ⊆ B := by
    intro v hv
    have hAdj := (Finset.mem_filter.mp hv).2.1
    rcases v with (v|⟨q,j|⟨j,b⟩⟩)
    · change i.val=0 ∧ owner p=v at hAdj
      simp [B,hAdj.2]
    · change p=q ∧ (ringNext i=j ∨ ringNext j=i) at hAdj
      obtain ⟨rfl,hJ|hJ⟩ := hAdj
      · simp [B,ring,hJ]
      · have he : ringPrev i=j := by rw [←hJ,ringPrev_next]
        simp [B,ring,he]
    · change p=q ∧ i=j.val at hAdj
      obtain ⟨rfl,rfl⟩ := hAdj
      have hj := j.property
      cases b <;> simp [B,leaves,hj,pinLeaf]
  have hl : leaves.card ≤ 2 := by
    by_cases h : i.val≠0
    · rw [show leaves = {pinLeaf p ⟨i,h⟩ false,pinLeaf p ⟨i,h⟩ true} from dif_pos h]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · rw [show leaves = ∅ from dif_neg h]
      simp
  have hB : B.card ≤ 5 := by
    have h1 := Finset.card_insert_le (.inl (owner p)) (insert (ring p (ringNext i)) (insert (ring p (ringPrev i)) leaves))
    have h2 := Finset.card_insert_le (ring (U := U) p (ringNext i)) (insert (ring p (ringPrev i)) leaves)
    have h3 := Finset.card_insert_le (ring (U := U) p (ringPrev i)) leaves
    change B.card ≤ _ at h1
    omega
  exact (Finset.card_le_card hsub).trans hB

theorem count_ge_two_of_distinct_active {W : Type*} [Fintype W] (G : SimpleGraph W)
    (x : W → Bool) (v w u : W) (hne : w≠u) (hw : G.Adj v w) (hu : G.Adj v u)
    (hxw : x w = true) (hxu : x u = true) : 2 ≤ count G x v := by
  classical
  exact Finset.one_lt_card.mpr
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hxw⟩,
     u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hxu⟩,hne⟩

theorem ring_reply_true (T : ℕ → Bool) (hT : PrefixOK T) (k : ℕ) (h1 : 2≤k) (h2 : k≤5) :
    T k = true := by rw [hT k h2]; simp [basePattern,show k≠1 by omega]

theorem pin_internal_forced (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (T : ℕ → Bool) (hT : PrefixOK T) (x : U ⊕ (P × PinV n) → Bool)
    (hx : Equilibrium (pinAttached G owner n hn) T x) (p : P) :
    (∀ i, x (ring p i) = true) ∧ (∀ i b, x (pinLeaf p i b) = false) := by
  have hHelper (i : Fin n) (hi : i.val≠0) : x (ring p i) = true := by
    cases he : x (ring p i)
    · let F := pinLeaf (U := U) p ⟨i,hi⟩ false
      let A := pinLeaf (U := U) p ⟨i,hi⟩ true
      have hF : x F = true := by rw [hx F,pinLeaf_count,he]; exact hT 0 (by decide)
      have hA : x A = true := by rw [hx A,pinLeaf_count,he]; exact hT 0 (by decide)
      have hD : F≠A := by simp [F,A,pinLeaf]
      have hc := count_ge_two_of_distinct_active (pinAttached G owner n hn) x (ring p i) F A hD
        ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hF hA
      have ht := ring_reply_true T hT _ hc (pin_ring_count_le_five G owner n hn x p i)
      rw [←hx] at ht
      rw [he] at ht
      contradiction
    · rfl
  have hRing (i : Fin n) : x (ring p i) = true := by
    by_cases hi : i.val≠0
    · exact hHelper i hi
    · have hz : i.val=0 := by omega
      have hN : (ringNext i).val≠0 := by
        have hh := ringNext_ne hn i
        intro h; exact hh (Fin.ext (h.trans hz.symm))
      have hP : (ringPrev i).val≠0 := by
        have hh := ringPrev_ne hn i
        intro h; exact hh (Fin.ext (h.trans hz.symm))
      have hD : ring (U := U) p (ringNext i) ≠ ring p (ringPrev i) := by
        intro he
        exact ring_neighbors_ne hn i (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj he)).2)
      have hc := count_ge_two_of_distinct_active (pinAttached G owner n hn) x (ring p i) _ _ hD
        ⟨rfl,Or.inl rfl⟩ ⟨rfl,Or.inr (ringNext_prev i)⟩ (hHelper _ hN) (hHelper _ hP)
      rw [hx]
      exact ring_reply_true T hT _ hc (pin_ring_count_le_five G owner n hn x p i)
  refine ⟨hRing,fun i b => ?_⟩
  rw [hx,pinLeaf_count,hRing]
  exact hT 1 (by decide)

end CofiniteGoods
#print axioms CofiniteGoods.pin_internal_forced
