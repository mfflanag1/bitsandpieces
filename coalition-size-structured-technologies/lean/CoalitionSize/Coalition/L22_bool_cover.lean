import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L06_le_F
import CoalitionSize.Coalition.L20_embed_facts

/-!
# Coalition skeleton lemma L22: `bool_cover`

Group: bridge. Difficulty guess: medium. Uses: le_F, embed_facts.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L22_bool_cover.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The `cover` field of `FanoK3.Admissible` for the restriction of a covering rule to 0/1 profiles.

**Proof hint.** If `k = 0`: every line `l` contains a point `r` (`decide`), so `x l ≤ Σ_l' [r ∈ l'] x l' ≤ 0`, hence `Σ x = 0` and both sides are `0`. If `k > 0`: `x / k` is feasible for `agg (embed P) (univ.filter (C ·))` (cast `hx` to `ℝ`, divide by `k`, use `(embed_facts P).2.2`); so `Σ x / k ≤ F (...) ≤ Σ_{i ∈ filter} y` (`le_F`, `h.cover`, `(embed_facts P).1`); finally `Finset.sum_filter` turns the filter sum into `Σ_i if C i then _ else 0`; multiply by `k`. -/
theorem bool_cover {y : RProfile → Fin 5 → ℝ} {κ : ℝ} (h : RAdmissible y κ) (P : FanoK3.Profile)
    (C : Fin 5 → Bool) (x : Fin 7 → ℕ) (k : ℕ)
    (hx : ∀ r, (∑ l, if FanoK3.onLine l r then x l else 0) ≤ k * FanoK3.cap P C r) :
    ((∑ l, x l : ℕ) : ℝ) ≤ (k : ℝ) * ∑ i, if C i then y (embed P) i else 0 := by
  have hsum : (∑ i, if C i then y (embed P) i else 0) =
      ∑ i ∈ univ.filter (fun i => C i = true), y (embed P) i := by
    rw [Finset.sum_filter]
  rw [hsum]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- k = 0: every activity level is zero
    subst hk
    have hx0 : ∀ l, x l = 0 := by
      intro l
      obtain ⟨r, hr⟩ : ∃ r, FanoK3.onLine l r = true := by
        revert l
        decide
      have h1 := hx r
      have h2 : x l ≤ ∑ l', if FanoK3.onLine l' r then x l' else 0 := by
        have := Finset.single_le_sum (f := fun l' => if FanoK3.onLine l' r then x l' else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        simpa [hr] using this
      omega
    simp [hx0]
  · -- k > 0: x / k is a feasible activity vector for the coalition's aggregate
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hfeas : Feasible (agg (embed P) (univ.filter fun i => C i = true))
        (fun l => (x l : ℝ) / k) := by
      refine ⟨fun l => by positivity, fun r => ?_⟩
      rw [(embed_facts P).2.2 C r]
      have hcast : (∑ l, if FanoK3.onLine l r then (x l : ℝ) else 0) ≤
          (k : ℝ) * (FanoK3.cap P C r : ℝ) := by
        exact_mod_cast hx r
      have hload : load (fun l => (x l : ℝ) / k) r =
          (∑ l, if FanoK3.onLine l r then (x l : ℝ) else 0) / k := by
        unfold load
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> simp
      rw [hload, div_le_iff₀ hkR]
      linarith
    have hle := le_F hfeas
    have hcov := h.cover (embed P) (embed_facts P).1 (univ.filter fun i => C i = true)
    have hT : (∑ l, x l : ℝ) / k ≤ ∑ i ∈ univ.filter (fun i => C i = true), y (embed P) i := by
      rw [Finset.sum_div]
      linarith
    rw [div_le_iff₀ hkR] at hT
    push_cast
    linarith

end Coalition
