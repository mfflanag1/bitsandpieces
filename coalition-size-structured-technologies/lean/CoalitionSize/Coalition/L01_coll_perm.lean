import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L01: `coll_perm`

Group: geom. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L01_coll_perm.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- A collineation `g` induces a permutation `π` of the seven Fano lines with `g(l) = π(l)`.

**Proof hint.** `choose f hf using hg` gives `f : Fin 7 → Fin 7` with `onLine (f l) (g r) = onLine l r`. `f` is injective: if `f l₁ = f l₂` then `onLine l₁ r = onLine l₂ r` for all `r` (use `hf` at `l₁`, `l₂` and the same `r`), and distinct lines have distinct rows (`decide` proves `∀ l₁ l₂ : Fin 7, (∀ r, FanoK3.onLine l₁ r = FanoK3.onLine l₂ r) → l₁ = l₂`). Then take `Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)`. -/
theorem coll_perm {g : Equiv.Perm (Fin 7)} (hg : FanoK3.IsColl g) :
    ∃ π : Equiv.Perm (Fin 7), ∀ l r, FanoK3.onLine (π l) (g r) = FanoK3.onLine l r := by
  choose f hf using hg
  have key : ∀ l₁ l₂ : Fin 7, (∀ r, FanoK3.onLine l₁ r = FanoK3.onLine l₂ r) → l₁ = l₂ := by
    decide
  have hinj : Function.Injective f := by
    intro l₁ l₂ hl
    apply key l₁ l₂
    intro r
    calc FanoK3.onLine l₁ r = FanoK3.onLine (f l₁) (g r) := (hf l₁ r).symm
      _ = FanoK3.onLine (f l₂) (g r) := by rw [hl]
      _ = FanoK3.onLine l₂ r := hf l₂ r
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun l r => hf l r⟩

end Coalition
