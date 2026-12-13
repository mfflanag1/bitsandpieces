import Guard

namespace CofiniteGoods
open scoped Classical
variable {V : Type*} [Fintype V]

theorem otherGuards_pos {x : V × Fin 3 → Bool} {u v : V}
    (hne : v ≠ u) (hu : x (u,2) = true) : 0 < otherGuards x v := by
  apply Finset.card_pos.mpr
  exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,hu⟩⟩

theorem all_guards_if_one {G : SimpleGraph V} {a s H : ℕ} {T : ℕ → Bool}
    {x : V × Fin 3 → Bool}
    (htail : ∀ n ≥ H, T n = true)
    (hx : WeightedEq (guardGraph G) (guardWeights a s H) T x)
    {u : V} (hu : x (u,2) = true) (v : V) : x (v,2) = true := by
  by_cases he : v = u
  · exact he.symm ▸ hu
  · rw [hx (v,2),guard_guard_count]
    have hh : H ≤ H * otherGuards x v := Nat.le_mul_of_pos_right H (otherGuards_pos he hu)
    exact htail _ (by omega)

theorem representatives_if_guards {G : SimpleGraph V} {a s H : ℕ} {T : ℕ → Bool}
    {x : V × Fin 3 → Bool} (htail : ∀ n ≥ H, T n = true)
    (hx : WeightedEq (guardGraph G) (guardWeights a s H) T x)
    (hguards : ∀ v, x (v,2) = true) (v : V) : x (v,1) = true := by
  rw [hx (v,1),guard_representative_count,hguards v]
  apply htail
  simp [bonus]

theorem no_nontrivial_if_no_guards {G : SimpleGraph V} {a s H : ℕ} {T : ℕ → Bool}
    {x : V × Fin 3 → Bool} (ha : T a = true) (hs : T s = true)
    (hx : WeightedEq (guardGraph G) (guardWeights a s H) T x)
    (hguards : ∀ v, x (v,2) = false) : ¬ Nontrivial x := by
  have hz (v : V) : otherGuards x v = 0 := by simp [otherGuards,hguards]
  have hr (v : V) : x (v,1) = false := by
    cases h : x (v,1)
    · rfl
    · have he := hx (v,2)
      simp [guard_guard_count,hguards,h,hz,bonus,hs] at he
  have hd (v : V) : x (v,0) = false := by
    cases h : x (v,0)
    · rfl
    · have he := hx (v,1)
      simp [guard_representative_count,hguards,hr,h,bonus,ha] at he
  rintro ⟨⟨v,i⟩,hv⟩
  fin_cases i
  · simp [hd] at hv
  · simp [hr] at hv
  · simp [hguards] at hv

theorem active_if_T0 {G : SimpleGraph V} {T : ℕ → Bool} {x : V → Bool} [Nonempty V]
    (h0 : T 0 = true) (h : Equilibrium G T x) : Nontrivial x := by
  classical
  by_contra hn
  obtain ⟨v⟩ := ‹Nonempty V›
  have hf (u : V) : x u = false := by
    cases he : x u
    · rfl
    · exact (hn ⟨u,he⟩).elim
  have hv := h v
  simp [hf,count,activeNeighbors,h0] at hv

theorem guard_bank_weighted_iff [_root_.Nontrivial V] (G : SimpleGraph V)
    (T : ℕ → Bool) (a s H : ℕ)
    (ha : T a = true) (hTranslate : ∀ k ≤ 5, T (s+a*k) = basePattern k)
    (htail : ∀ n ≥ H, T n = true) (hdegree : ∀ x v, count G x v ≤ 5) :
    (∃ x, WeightedEq (guardGraph G) (guardWeights a s H) T x ∧ CofiniteGoods.Nontrivial x) ↔
    (∃ x, Equilibrium G basePattern x ∧ CofiniteGoods.Nontrivial x) := by
  have hs : T s = true := by simpa [basePattern] using hTranslate 0 (by decide)
  constructor
  · rintro ⟨x,hx,hn⟩
    have hex : ∃ u, x (u,2) = true := by
      by_contra hh
      push Not at hh
      have hg (v : V) : x (v,2) = false := Bool.eq_false_iff.mpr (hh v)
      exact no_nontrivial_if_no_guards ha hs hx hg hn
    obtain ⟨u,hu⟩ := hex
    have hg := all_guards_if_one htail hx hu
    have hr := representatives_if_guards htail hx hg
    let z := fun v : V => x (v,0)
    have hZ : Equilibrium G basePattern z := by
      intro v
      have he := hx (v,0)
      rw [guard_data_count,hr v] at he
      change z v = T (a*count G z v+s) at he
      rw [Nat.add_comm,hTranslate _ (hdegree _ _)] at he
      exact he
    exact ⟨z,hZ,active_if_T0 (by decide) hZ⟩
  · rintro ⟨z,hz,_⟩
    let x : V × Fin 3 → Bool := fun u => if u.2 = 0 then z u.1 else true
    have hrep (v : V) : x (v,1) = true := rfl
    have hguard (v : V) : x (v,2) = true := rfl
    refine ⟨x,?_,?_⟩
    · rintro ⟨v,i⟩
      fin_cases i
      · change x (v,0) = T (weightedCount (guardGraph G) (guardWeights a s H) x (v,0))
        rw [guard_data_count,hrep v]
        change z v = T (a*count G z v+s)
        rw [Nat.add_comm,hTranslate _ (hdegree _ _)]
        exact hz v
      · change x (v,1) = T (weightedCount (guardGraph G) (guardWeights a s H) x (v,1))
        rw [guard_representative_count,hrep v,hguard v]
        apply Eq.symm
        apply htail
        simp [bonus]
      · change x (v,2) = T (weightedCount (guardGraph G) (guardWeights a s H) x (v,2))
        rw [guard_guard_count,hguard v]
        apply Eq.symm
        apply htail
        obtain ⟨u,hu⟩ := exists_ne v
        have hh : H ≤ H * otherGuards x v :=
          Nat.le_mul_of_pos_right H (otherGuards_pos (Ne.symm hu) (hguard u))
        omega
    · obtain ⟨v⟩ := (inferInstance : Nonempty V)
      exact ⟨(v,2),hguard v⟩

theorem guard_bank_reduction_iff [_root_.Nontrivial V] (G : SimpleGraph V)
    (T : ℕ → Bool) (a s H : ℕ) (ha0 : 0 < a) (hs0 : 0 < s) (hH0 : 0 < H)
    (ha : T a = true) (hTranslate : ∀ k ≤ 5, T (s+a*k) = basePattern k)
    (htail : ∀ n ≥ H, T n = true) (hdegree : ∀ x v, count G x v ≤ 5) :
    (∃ x, Equilibrium (variableBlowup (guardGraph G) (guardWeights a s H)) T x ∧ CofiniteGoods.Nontrivial x) ↔
    (∃ x, Equilibrium G basePattern x ∧ CofiniteGoods.Nontrivial x) := by
  rw [variableBlowup_correspondence]
  · exact guard_bank_weighted_iff G T a s H ha hTranslate htail hdegree
  · rintro ⟨v,i⟩
    fin_cases i <;> assumption

def smallest01 (k : ℕ) : Bool := decide (k ≠ 0 ∧ k ≠ 2)

theorem smallest_cofinite_T0_false_iff [_root_.Nontrivial V] (G : SimpleGraph V)
    (hdegree : ∀ x v, count G x v ≤ 5) :
    (∃ x, Equilibrium (variableBlowup (guardGraph G) (guardWeights 1 1 3)) smallest01 x ∧
      CofiniteGoods.Nontrivial x) ↔ (∃ x, Equilibrium G basePattern x ∧ CofiniteGoods.Nontrivial x) := by
  apply guard_bank_reduction_iff G smallest01 1 1 3 (by decide) (by decide) (by decide) (by decide) _ _ hdegree
  · intro k hk
    interval_cases k <;> decide
  · intro n hn
    unfold smallest01
    simp only [decide_eq_true_eq]
    omega

end CofiniteGoods
#print axioms CofiniteGoods.guard_bank_reduction_iff
#print axioms CofiniteGoods.smallest_cofinite_T0_false_iff
