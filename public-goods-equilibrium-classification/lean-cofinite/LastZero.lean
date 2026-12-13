import Copies

namespace CofiniteGoods
variable {V : Type*} [Fintype V]

theorem shifted_last_zero_prefix (T : ℕ → Bool) (s z : ℕ) (hsz : s < z)
    (hs : T s = true) (hz : T z = false) (htail : ∀ n > z, T n = true) (k : ℕ) :
    T (s+(z-s)*k) = basePattern k := by
  have hD : 0 < z-s := by omega
  cases k with
  | zero => simpa [basePattern] using hs
  | succ k =>
    cases k with
    | zero =>
      have he : s+(z-s)*1 = z := by omega
      rw [he,hz]
      rfl
    | succ k =>
      have hk : z < s+(z-s)*(k+1+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        have hc : z-s ≤ (z-s)*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [htail _ hk]
      simp [basePattern]

theorem last_zero_shared_switch [Nonempty V] (G : SimpleGraph V) (T : ℕ → Bool)
    (s z g : ℕ) (hs0 : 0<s) (hsz : s<z)
    (h0 : T 0 = false) (hs : T s = true) (ha : T (z-s) = false) (hz : T z = false)
    (htail : ∀ n > z, T n = true) (hg : GirthAtLeast G g) (hgap : z < (z-s)*g)
    (hdegree : ∀ x v, count G x v ≤ 5) :
    (∃ x, Equilibrium (variableBlowup (switchGraph (copies G (Fin (z+1)))) (switchWeights (z-s) s)) T x ∧
      Nontrivial x) ↔ (∃ x, Equilibrium G basePattern x ∧ Nontrivial x) :=
  shared_switch_reduction_iff G T (z-s) s z g (by omega) hs0 h0 ha htail hg hgap
    (fun k _ => shifted_last_zero_prefix T s z hsz hs hz htail k) hdegree

theorem last_zero_guard_bank [_root_.Nontrivial V] (G : SimpleGraph V) (T : ℕ → Bool)
    (s z : ℕ) (hs0 : 0<s) (hsz : s<z)
    (hs : T s = true) (ha : T (z-s) = true) (hz : T z = false)
    (htail : ∀ n > z, T n = true) (hdegree : ∀ x v, count G x v ≤ 5) :
    (∃ x, Equilibrium (variableBlowup (guardGraph G) (guardWeights (z-s) s (z+1))) T x ∧
      Nontrivial x) ↔ (∃ x, Equilibrium G basePattern x ∧ Nontrivial x) :=
  guard_bank_reduction_iff G T (z-s) s (z+1) (by omega) hs0 (by omega) ha
    (fun k _ => shifted_last_zero_prefix T s z hsz hs hz htail k) (fun n hn => htail n (by omega)) hdegree

end CofiniteGoods
#print axioms CofiniteGoods.shifted_last_zero_prefix
#print axioms CofiniteGoods.last_zero_shared_switch
#print axioms CofiniteGoods.last_zero_guard_bank
