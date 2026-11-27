import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L39: `simp_alloc_congr`

Group: simplex. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L39_simp_alloc_congr.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `alloc q π` only depends on `π` through the indices `k < q`.

**Proof hint.** First `π.ell s = π'.ell s` for `s ≤ q` (`Params.ell`, `Finset.sum_congr rfl`, `Finset.mem_range`; all summands have `k < s ≤ q`). Then `funext ⟨a, t⟩; rcases t with s | k | k; fin_cases a; simp [alloc, Params.o]` and rewrite with the agreement at `k.val < q` (`k.isLt`) and at `s.val ≤ q` (`Nat.lt_succ_iff.mp s.isLt`). -/
theorem simp_alloc_congr {q : ℕ} {π π' : Params} (h : π.Agree q π') : alloc q π = alloc q π' := by
  obtain ⟨hα, hl0, hdr⟩ := h
  have hell : ∀ s, s ≤ q → π.ell s = π'.ell s := by
    intro s hs
    unfold Params.ell
    rw [hl0]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨h1, h2, h3, h4⟩ := hdr k (by omega)
    simp only [hα, h1, h2, h3, h4]
  funext ⟨a, t⟩
  rcases t with s | k | k
  · have hs := hell s.val (by have := s.isLt; omega)
    fin_cases a <;> simp [alloc, hα, hs]
  · obtain ⟨hd, -, he, -⟩ := hdr k.val k.isLt
    have ho : π.o k.val = π'.o k.val := by
      unfold Params.o
      rw [hell k.val (by have := k.isLt; omega), he]
    fin_cases a <;> simp [alloc, hd, ho]
  · obtain ⟨-, hr, -, -⟩ := hdr k.val k.isLt
    fin_cases a <;> simp [alloc, hα, hr]

end TriMarket.Gaps
