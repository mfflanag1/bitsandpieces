import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L09: `exists_lexMax_prefix`

Group: realgen. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L09_exists_lexMax_prefix.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Successive maximisation over compact sets (paper l. 309–310: the leximin allocation "exists by successive maximisation over compact sets"): after `m` rounds, a nonempty compact `K' ⊆ K` that is a full level set of the first `m` coordinates and on which those coordinates are lexicographically maximal.

**Proof hint.** Induction on `m`. `m = 0`: `K' = K`. Step `m → m+1` (with `m < n`, `k₀ := ⟨m, _⟩`): from `K'` take `x₀ ∈ K'` maximising `F · k₀` on `K'` (`IsCompact.exists_isMaxOn`, continuity `hF k₀`), and set `K'' := K' ∩ {x | F x k₀ = F x₀ k₀}` (compact: `IsCompact.inter_right`, `isClosed_eq (hF k₀) continuous_const`). Closure property: if `y ∈ K` agrees with `x ∈ K''` below `m+1`, it agrees below `m`, so `y ∈ K'`, and `F y k₀ = F x k₀`, so `y ∈ K''`. Agreement below `m+1`: below `m` from `K'`, at `m` by definition. Maximality at `k < m` from `K'`; at `k = k₀`: `y ∈ K` agreeing with `x` below `m` lies in `K'` (closure property of `K'`), so `F y k₀ ≤ F x₀ k₀ = F x k₀`. Indices: `Fin.lt_def`, `omega`. -/
theorem exists_lexMax_prefix {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (F : X → Fin n → ℝ)
    (hF : ∀ k, Continuous fun x => F x k) (m : ℕ) (hm : m ≤ n) :
    ∃ K' ⊆ K, K'.Nonempty ∧ IsCompact K' ∧
      (∀ x ∈ K', ∀ y ∈ K, (∀ j : Fin n, j.val < m → F y j = F x j) → y ∈ K') ∧
      (∀ x ∈ K', ∀ x' ∈ K', ∀ j : Fin n, j.val < m → F x j = F x' j) ∧
      ∀ x ∈ K', ∀ y ∈ K, ∀ k : Fin n, k.val < m → (∀ j, j < k → F y j = F x j) →
        F y k ≤ F x k := by
  induction m with
  | zero =>
    exact ⟨K, subset_rfl, hne, hK, fun _ _ y hy _ => hy,
      fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ _ k hk _ => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨K', hK'K, hne', hK'c, hcl, hag, hmx⟩ := ih (by omega)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, k₀.val = m := ⟨⟨m, by omega⟩, rfl⟩
    obtain ⟨x₀, hx₀, hmax₀⟩ := hK'c.exists_isMaxOn hne' (hF k₀).continuousOn
    refine ⟨K' ∩ {x | F x k₀ = F x₀ k₀}, fun x hx => hK'K hx.1, ⟨x₀, hx₀, rfl⟩,
      hK'c.inter_right (isClosed_eq (hF k₀) continuous_const), ?_, ?_, ?_⟩
    · rintro x ⟨hxK', hxF⟩ y hy h
      have e1 : F x k₀ = F x₀ k₀ := hxF
      refine ⟨hcl x hxK' y hy (fun j hj => h j (by omega)), ?_⟩
      show F y k₀ = F x₀ k₀
      rw [← e1]
      exact h k₀ (by omega)
    · rintro x ⟨hxK', hxF⟩ x' ⟨hxK'', hxF'⟩ j hj
      have e1 : F x k₀ = F x₀ k₀ := hxF
      have e2 : F x' k₀ = F x₀ k₀ := hxF'
      by_cases hjm : j.val < m
      · exact hag x hxK' x' hxK'' j hjm
      · have hj0 : j = k₀ := Fin.ext (by omega)
        rw [hj0, e1, e2]
    · rintro x ⟨hxK', hxF⟩ y hy k hk hlt
      have e1 : F x k₀ = F x₀ k₀ := hxF
      by_cases hkm : k.val < m
      · exact hmx x hxK' y hy k hkm hlt
      · have hkk : k = k₀ := Fin.ext (by omega)
        have hyK' : y ∈ K' := hcl x hxK' y hy (fun j hj => hlt j (Fin.lt_def.2 (by omega)))
        rw [hkk, e1]
        exact isMaxOn_iff.1 hmax₀ y hyK'

end TriMarket.Gaps
