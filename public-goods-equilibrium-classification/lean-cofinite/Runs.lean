import Mathlib.Tactic

namespace CofiniteGoods
open scoped Classical

def NatRun (P : ℕ → Prop) (a k : ℕ) : Prop := ∀ t<k, P (a+t)

theorem maximal_adjacent_run (P : ℕ → Prop) (L : ℕ) (bounded : ∀ i, P i → i<L)
    (seed : ∃ i, P i ∧ P (i+1)) :
    ∃ a k, 2≤k ∧ NatRun P a k ∧ (∀ j, j+1=a → ¬P j) ∧ ¬P (a+k) := by
  classical
  let Q := fun k => ∃ a, NatRun P a k
  have hQ (k : ℕ) (hk : Q k) : k≤L := by
    obtain ⟨a,ha⟩ := hk
    by_cases h : k=0
    · omega
    · have hb := bounded _ (ha (k-1) (by omega))
      omega
  have h2 : Q 2 := by
    obtain ⟨i,hi,hj⟩ := seed
    refine ⟨i,fun t ht => ?_⟩
    interval_cases t <;> assumption
  let k := Nat.findGreatest Q L
  have hk : 2≤k := Nat.le_findGreatest (hQ _ h2) h2
  obtain ⟨a,ha⟩ := Nat.findGreatest_spec (hQ _ h2) h2
  have hMax : ¬Q (k+1) := by
    intro h
    have h' := Nat.le_findGreatest (hQ _ h) h
    change k+1≤k at h'
    omega
  refine ⟨a,k,hk,ha,?_,?_⟩
  · intro j hj hJ
    apply hMax
    refine ⟨j,fun t ht => ?_⟩
    by_cases hz : t=0
    · simpa [hz] using hJ
    · have he : j+t = a+(t-1) := by omega
      rw [he]
      exact ha (t-1) (by omega)
  · intro hA
    apply hMax
    refine ⟨a,fun t ht => ?_⟩
    by_cases ht' : t<k
    · exact ha t ht'
    · have he : t=k := by omega
      exact he ▸ hA

end CofiniteGoods
#print axioms CofiniteGoods.maximal_adjacent_run
