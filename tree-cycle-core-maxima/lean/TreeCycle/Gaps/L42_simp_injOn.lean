import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L38_simp_toParams_alloc

/-!
# Gaps lemma L42: `simp_injOn`

Group: simplex. Difficulty guess: medium. Uses: `simp_toParams_alloc` (L38_simp_toParams_alloc).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L42_simp_injOn.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:simplex`: the map from the simplex to the core is injective on the affine hull `Σ w = 1` (so the core is affinely isomorphic to the simplex).

**Proof hint.** By `simp_toParams_alloc` for `paramsOf q w` and `paramsOf q w'` and `h`, `paramsOf q w` and `paramsOf q w'` agree. Hence `w` and `w'` agree at `Sum.inl ()` (`div_left_injective`/`field_simp`), at `Sum.inr (Sum.inl ())` and at every `(k, i)` (`fin_cases i`, `dif_pos k.isLt`). The last coordinate follows from `hw`, `hw'` (`Fintype.sum_sum_type`, sum of the other coordinates equal). `funext x; rcases x with _ | _ | ⟨k, i⟩ | _`. -/
theorem simp_injOn {q : ℕ} {w w' : SIdx q → ℚ} (hw : ∑ k, w k = 1) (hw' : ∑ k, w' k = 1)
    (h : alloc q (paramsOf q w) = alloc q (paramsOf q w')) : w = w' := by
  have h1 := simp_toParams_alloc q (paramsOf q w)
  have h2 := simp_toParams_alloc q (paramsOf q w')
  rw [h] at h1
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  have hα' : (paramsOf q w).α = (paramsOf q w').α := a1.symm.trans a2
  have hl0' : (paramsOf q w).l0 = (paramsOf q w').l0 := b1.symm.trans b2
  have hdr' : ∀ k < q, (paramsOf q w).d k = (paramsOf q w').d k ∧
      (paramsOf q w).r k = (paramsOf q w').r k ∧ (paramsOf q w).e k = (paramsOf q w').e k ∧
      (paramsOf q w).f k = (paramsOf q w').f k := fun k hk =>
    ⟨(c1 k hk).1.symm.trans (c2 k hk).1, (c1 k hk).2.1.symm.trans (c2 k hk).2.1,
      (c1 k hk).2.2.1.symm.trans (c2 k hk).2.2.1, (c1 k hk).2.2.2.symm.trans (c2 k hk).2.2.2⟩
  have hq : ((q : ℚ) + 1) ≠ 0 := by positivity
  have hpt : ∀ x : SIdx q, x ≠ Sum.inr (Sum.inr (Sum.inr ())) → w x = w' x := by
    rintro (_ | _ | ⟨k, i⟩ | _) hne
    · exact (div_left_inj' hq).mp hα'
    · exact hl0'
    · obtain ⟨d1, r1, e1, f1⟩ := hdr' k.val k.isLt
      simp only [paramsOf, dif_pos k.isLt] at d1 r1 e1 f1
      fin_cases i
      · exact d1
      · exact r1
      · exact e1
      · exact f1
    · exact absurd rfl hne
  funext x
  by_cases hx : x = Sum.inr (Sum.inr (Sum.inr ()))
  · subst hx
    have s1 := Finset.add_sum_erase Finset.univ w
      (Finset.mem_univ (Sum.inr (Sum.inr (Sum.inr ())) : SIdx q))
    have s2 := Finset.add_sum_erase Finset.univ w'
      (Finset.mem_univ (Sum.inr (Sum.inr (Sum.inr ())) : SIdx q))
    have hs : ∑ y ∈ Finset.univ.erase (Sum.inr (Sum.inr (Sum.inr ()))), w y =
        ∑ y ∈ Finset.univ.erase (Sum.inr (Sum.inr (Sum.inr ()))), w' y :=
      Finset.sum_congr rfl (fun y hy => hpt y (Finset.ne_of_mem_erase hy))
    rw [hw] at s1
    rw [hw'] at s2
    linarith
  · exact hpt x hx

end TriMarket.Gaps
