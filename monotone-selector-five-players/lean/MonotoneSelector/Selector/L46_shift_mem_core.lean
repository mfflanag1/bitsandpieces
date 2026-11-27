import MonotoneSelector.Selector.Defs

/-!
# Lemma L46: `shift_mem_core`

Group: C. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

private lemma shiftPt_sum {n : ℕ} (y : Fin n → ℝ) (istar : Fin n) (c : ℝ) (T : Finset (Fin n)) :
    ∑ i ∈ T, shiftPt y istar c i = ∑ i ∈ T, y i + if istar ∈ T then c else 0 := by
  simp [shiftPt, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- Proofs of Theorems `thm:C`/`thm:Cstar`: `x^k = y + (G_k - g) e_{i*} ∈ C(v^k)`.

**Proof hint.** `Σ_{i∈T} shiftPt y i* c i = y(T) + c·[i* ∈ T]` (`shiftPt`, `Finset.sum_add_distrib`, `Finset.sum_ite_eq'`). Efficiency: `T = univ`, `y(N) = W(N) = g` (`hy.1`, `hWN`), so the total is `G_k` (`BlockFamily.G`). Coalitions: `T = univ` as above; `T = ∅`: `hk0`; otherwise `v^k(T) ≤ W(T) + (G_k - g)[i* ∈ T] ≤ y(T) + (G_k - g)[i* ∈ T]` by `hle` and `hy.2 T`. Paper: "if `i* ∉ S`, `x^k(S) = y(S) ≥ W_{i*}(S) ≥ v^k(S)`; if `i* ∈ S`, `x^k(S) = y(S) + G_k - g ≥ …`". -/
theorem shift_mem_core {n : ℕ} {ι E : Type*} [Fintype ι] [Nonempty ι] (F : BlockFamily n ι E)
    (W : Finset (Fin n) → ℝ) (istar : Fin n) (k : ι) (y : Fin n → ℝ) (hy : y ∈ Core W)
    (hWN : W univ = F.gmin) (hk0 : F.v k ∅ ≤ 0)
    (hle : ∀ S, S ≠ univ → S ≠ ∅ →
      F.v k S - (F.G k - F.gmin) * (if istar ∈ S then 1 else 0) ≤ W S) :
    shiftPt y istar (F.G k - F.gmin) ∈ Core (F.v k) := by
  have hG : F.G k = F.v k univ := rfl
  have hfull : ∑ i, shiftPt y istar (F.G k - F.gmin) i = F.v k univ := by
    rw [shiftPt_sum]
    have := hy.1
    rw [hWN] at this
    simp only [mem_univ, if_true]
    linarith
  refine ⟨hfull, fun T => ?_⟩
  by_cases hT : T = univ
  · subst hT; rw [hfull]
  by_cases hE : T = ∅
  · subst hE; simpa using hk0
  have h1 := hle T hT hE
  have h2 := hy.2 T
  rw [shiftPt_sum]
  have hW : W T ≤ ∑ i ∈ T, y i := h2
  split_ifs at h1 ⊢ <;> linarith

end Selector
