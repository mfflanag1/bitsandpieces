import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L01_coll_perm
import CoalitionSize.Coalition.L06_le_F

/-!
# Coalition skeleton lemma L09: `F_perm_le`

Group: geom. Difficulty guess: medium. Uses: coll_perm, le_F.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L09_F_perm_le.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Relabelling resources by a collineation does not lower `F` (one inequality).

**Proof hint.** Take `π` from `coll_perm hg`. `csSup_le` (nonempty: `x = 0`); for `x` feasible for `c` put `x' l = x (π.symm l)`. Then `load x' r = load x (g.symm r)`: reindex the sum over lines by `π` (`Equiv.sum_comp π`) and use `hπ l (g.symm r)` with `Equiv.apply_symm_apply`. So `x'` is feasible for `fun r => c (g.symm r)`, and `Σ x' = Σ x` (`Equiv.sum_comp π.symm`). Conclude with `le_F`. -/
theorem F_perm_le {g : Equiv.Perm (Fin 7)} (hg : FanoK3.IsColl g) {c : Fin 7 → ℝ}
    (hc : ∀ r, 0 ≤ c r) : F c ≤ F (fun r => c (g.symm r)) := by
  obtain ⟨π, hπ⟩ := coll_perm hg
  have hπ' : ∀ m r, FanoK3.onLine (π m) r = FanoK3.onLine m (g.symm r) := by
    intro m r
    have h := hπ m (g.symm r)
    rwa [Equiv.apply_symm_apply] at h
  have hne : ((fun x : Fin 7 → ℝ => ∑ l, x l) '' {x | Feasible c x}).Nonempty :=
    ⟨∑ l, (0 : Fin 7 → ℝ) l, (0 : Fin 7 → ℝ), ⟨fun l => by simp, fun r => by simp [load, hc r]⟩, rfl⟩
  unfold F
  apply csSup_le hne
  rintro _ ⟨x, hx, rfl⟩
  have hload : ∀ r, load (fun l => x (π.symm l)) r = load x (g.symm r) := by
    intro r
    have e := Equiv.sum_comp π (fun l => if FanoK3.onLine l r then x (π.symm l) else 0)
    simp only [Equiv.symm_apply_apply] at e
    simp only [load]
    rw [← e]
    apply Finset.sum_congr rfl
    intro m _
    rw [hπ' m r]
  have hx' : Feasible (fun r => c (g.symm r)) (fun l => x (π.symm l)) :=
    ⟨fun l => hx.1 _, fun r => by rw [hload r]; exact hx.2 (g.symm r)⟩
  have h1 : ∑ l, x (π.symm l) ≤ F (fun r => c (g.symm r)) := le_F hx'
  rw [Equiv.sum_comp π.symm x] at h1
  exact h1

end Coalition
