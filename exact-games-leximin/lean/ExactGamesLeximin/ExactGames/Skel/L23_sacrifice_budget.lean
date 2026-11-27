import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L23: `sacrifice_budget`

Group: sec5. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 5.1** (sacrifice budget, l. 720–741), for a cut `(L, {r})`: weights `λ_i ≥ 0` on `φ`-tight coalitions `{r} ∪ Q_i`, `Q_i ⊆ L`, with loads `c_j ≤ 1` on `L` satisfy `γ(Λ - 1) ≤ Σ_{j∈L} (1 - c_j) φ_j`, `γ = φ_r`, `Λ = Σ λ_i`. (Stated for any `φ ∈ Core(v)`; the paper's `φ = Lmin(v)` is not used.)

**Proof hint.** Exactness of `{r}` and zero-normalization give `z ∈ Core v` with `z r = 0`; `z ≥ 0`. For each `i`: `xs z (insert r (Q i)) ≥ v _ = xs φ (insert r (Q i))`, i.e. `xs z (Q i) ≥ φ r + xs φ (Q i)` (`r ∉ Q i`, `Finset.sum_insert`). Multiply by `lam i`, sum over `i`, swap sums (`Finset.sum_comm`, `Finset.sum_ite_mem`): `Σ_{j∈L} c_j z_j ≥ Λ φ_r + Σ_{j∈L} c_j φ_j`. Also `Σ c_j z_j ≤ xs z L = v univ = φ r + xs φ L` (`0 ≤ c_j ≤ 1`, `z ≥ 0`, `hN`). `linarith`/`nlinarith`. -/
theorem sacrifice_budget {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : φ ∈ Core v) {L : Finset (Fin n)} {r : Fin n} (hr : r ∉ L)
    (hN : insert r L = univ) {ι : Type} [Fintype ι] (Q : ι → Finset (Fin n)) (lam : ι → ℝ)
    (hQ : ∀ i, Q i ⊆ L) (hT : ∀ i, Tight v φ (insert r (Q i))) (hlam : ∀ i, 0 ≤ lam i)
    (hc : ∀ j ∈ L, load Q lam j ≤ 1) :
    φ r * (∑ i, lam i - 1) ≤ ∑ j ∈ L, (1 - load Q lam j) * φ j := by
  have hswap : ∀ w : Fin n → ℝ, ∑ i, lam i * xs w (Q i) = ∑ j ∈ L, load Q lam j * w j := by
    intro w
    have h1 : ∀ i, lam i * xs w (Q i) = ∑ j ∈ L, (if j ∈ Q i then lam i * w j else 0) := by
      intro i
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hQ i)]
      unfold xs
      rw [Finset.mul_sum]
    simp only [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [load, Finset.sum_mul, ite_mul, zero_mul]
  obtain ⟨z, zC, hzr⟩ : ∃ z ∈ Core v, z r = 0 := by
    obtain ⟨z, hzC, hzS⟩ := hv {r} (singleton_nonempty r)
    refine ⟨z, hzC, ?_⟩
    have h0 : v {r} = 0 := hz r
    unfold xs at hzS
    simp only [Finset.sum_singleton] at hzS
    linarith
  have hznn : ∀ k, 0 ≤ z k := fun k => nonneg_of_core hz zC k
  have hper : ∀ i, φ r + xs φ (Q i) ≤ xs z (Q i) := by
    intro i
    have hrQ : r ∉ Q i := fun h => hr (hQ i h)
    have e1 : xs z (insert r (Q i)) = z r + xs z (Q i) := by
      unfold xs
      exact Finset.sum_insert hrQ
    have e2 : xs φ (insert r (Q i)) = φ r + xs φ (Q i) := by
      unfold xs
      exact Finset.sum_insert hrQ
    have hcore := zC.2 (insert r (Q i))
    have hT' : xs φ (insert r (Q i)) = v (insert r (Q i)) := hT i
    linarith
  have hsumI : ∑ i, lam i * (φ r + xs φ (Q i)) ≤ ∑ i, lam i * xs z (Q i) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hper i) (hlam i))
  have hL1 : ∑ i, lam i * (φ r + xs φ (Q i)) = (∑ i, lam i) * φ r + ∑ i, lam i * xs φ (Q i) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hL1] at hsumI
  have hsw1 := hswap z
  have hsw2 := hswap φ
  have hC : ∑ j ∈ L, load Q lam j * z j ≤ xs z L :=
    Finset.sum_le_sum (fun j hj => mul_le_of_le_one_left (hznn j) (hc j hj))
  have hzL : xs z L = φ r + xs φ L := by
    have hz' : xs z univ = z r + xs z L := by
      rw [← hN]
      unfold xs
      exact Finset.sum_insert hr
    have hφ' : xs φ univ = φ r + xs φ L := by
      rw [← hN]
      unfold xs
      exact Finset.sum_insert hr
    have h1 : xs z univ = v univ := zC.1
    have h2 : xs φ univ = v univ := hφ.1
    linarith
  have hRHS : ∑ j ∈ L, (1 - load Q lam j) * φ j = xs φ L - ∑ j ∈ L, load Q lam j * φ j := by
    unfold xs
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  have key : φ r * (∑ i, lam i - 1) = (∑ i, lam i) * φ r - φ r := by ring
  rw [key, hRHS]
  linarith

end ExactGames.Skel
