import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L24: `overload`

Group: sec5. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 5.3** (overload, l. 765–787). Weights on `x`-tight coalitions with load `2` at `d ∈ H`, `1` on `H ∖ {d}` and `c_i ∈ [0,1]` off `H` give `x_d ≤ Σ_{i∉H} (1 - c_i) x_i`. (The paper's 'proper' and `H ≠ N` are not needed and dropped.)

**Proof hint.** `z ∈ Core v` with `z d = 0` (exactness of `{d}`, zero-normalization); `Δ = z - x`. Each `Δ(T_k) ≥ 0` (tight, `z` in the core), so `0 ≤ Σ_k λ_k Δ(T_k) = Σ_i load_i Δ_i` (`Finset.sum_comm`) `= 2Δ_d + Σ_{H∖{d}} Δ_i + Σ_{i∉H} c_i Δ_i`. Use `Σ_i Δ_i = 0`, `Δ_d = -x_d`, `-Δ_i ≤ x_i` (`z ≥ 0`) and `1 - c_i ≥ 0`. Split `univ = H ∪ Hᶜ` (`Finset.sum_add_sum_compl`) and `H = insert d (H.erase d)`. -/
theorem overload {n : ℕ} {v : Finset (Fin n) → ℝ} {x : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hx : x ∈ Core v) {H : Finset (Fin n)} {d : Fin n} (hd : d ∈ H)
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin n)) (lam : ι → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (hT : ∀ k, Tight v x (T k)) (hd2 : load T lam d = 2)
    (hH : ∀ i ∈ H, i ≠ d → load T lam i = 1)
    (hc : ∀ i ∉ H, 0 ≤ load T lam i ∧ load T lam i ≤ 1) :
    x d ≤ ∑ i ∈ Hᶜ, (1 - load T lam i) * x i := by
  have swap : ∀ w : Fin n → ℝ, ∑ k, lam k * xs w (T k) = ∑ i, load T lam i * w i := by
    intro w
    have h1 : ∀ k, lam k * xs w (T k) = ∑ i, (if i ∈ T k then lam k * w i else 0) := by
      intro k
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      unfold xs
      rw [Finset.mul_sum]
    simp only [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [load, Finset.sum_mul, ite_mul, zero_mul]
  obtain ⟨z, zC, hzd⟩ : ∃ z ∈ Core v, z d = 0 := by
    obtain ⟨z, hzC, hzS⟩ := hv {d} (singleton_nonempty d)
    refine ⟨z, hzC, ?_⟩
    have h0 : v {d} = 0 := hz d
    unfold xs at hzS
    simp only [Finset.sum_singleton] at hzS
    linarith
  have hznn : ∀ k, 0 ≤ z k := fun k => nonneg_of_core hz zC k
  have hsub : ∀ S : Finset (Fin n), xs (fun i => z i - x i) S = xs z S - xs x S := fun S => by
    simp only [xs, Finset.sum_sub_distrib]
  have key2 : ∑ k, lam k * xs (fun i => z i - x i) (T k) = ∑ i, load T lam i * (z i - x i) :=
    swap _
  have hpos : 0 ≤ ∑ i, load T lam i * (z i - x i) := by
    rw [← key2]
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (hlam k)
    rw [hsub]
    have hTk : xs x (T k) = v (T k) := hT k
    have := zC.2 (T k)
    linarith
  have hu : ∑ i, (z i - x i) = 0 := by
    have h1 : xs z univ = v univ := zC.1
    have h2 : xs x univ = v univ := hx.1
    unfold xs at h1 h2
    rw [Finset.sum_sub_distrib]
    linarith
  have hA : ∑ i ∈ H, (z i - x i) + ∑ i ∈ Hᶜ, (z i - x i) = 0 := by
    rw [Finset.sum_add_sum_compl]
    exact hu
  have hsplit : ∑ i, load T lam i * (z i - x i) =
      ∑ i ∈ H, load T lam i * (z i - x i) + ∑ i ∈ Hᶜ, load T lam i * (z i - x i) :=
    (Finset.sum_add_sum_compl H _).symm
  have hHd : ∑ i ∈ H, load T lam i * (z i - x i) =
      load T lam d * (z d - x d) + ∑ i ∈ H.erase d, load T lam i * (z i - x i) :=
    (Finset.add_sum_erase H _ hd).symm
  rw [hd2] at hHd
  have hHe : ∑ i ∈ H.erase d, load T lam i * (z i - x i) = ∑ i ∈ H.erase d, (z i - x i) :=
    Finset.sum_congr rfl (fun i hi => by
      rw [hH i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1, one_mul])
  have hHe2 : (z d - x d) + ∑ i ∈ H.erase d, (z i - x i) = ∑ i ∈ H, (z i - x i) :=
    Finset.add_sum_erase H (fun i => z i - x i) hd
  have hLd : ∑ i ∈ Hᶜ, (load T lam i - 1) * (z i - x i) =
      ∑ i ∈ Hᶜ, load T lam i * (z i - x i) - ∑ i ∈ Hᶜ, (z i - x i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hterm : ∑ i ∈ Hᶜ, (load T lam i - 1) * (z i - x i) ≤
      ∑ i ∈ Hᶜ, (1 - load T lam i) * x i :=
    Finset.sum_le_sum (fun i hi => by
      obtain ⟨_, h1⟩ := hc i (Finset.mem_compl.mp hi)
      have := mul_nonneg (sub_nonneg.mpr h1) (hznn i)
      nlinarith)
  have hzd' : z d - x d = -x d := by
    rw [hzd]
    ring
  linarith

end ExactGames.Skel
