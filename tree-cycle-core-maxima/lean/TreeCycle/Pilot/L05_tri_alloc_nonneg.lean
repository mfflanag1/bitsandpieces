import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L04_tri_ell_facts

/-!
# Pilot lemma L05: `tri_alloc_nonneg`

Group: triangle. Difficulty guess: medium. Uses: `tri_ell_facts` (L04_tri_ell_facts).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L05_tri_alloc_nonneg.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:simplex`, 'Nonnegativity': every coordinate of the allocation with feasible parameters is nonnegative.

**Proof hint.** `obtain ⟨a, t⟩ := i`; `rcases t with s | k | k` (i.e. `L s`, `O k`, `R k`); `fin_cases a`;
`simp [alloc, Params.o]`. Facts (from `tri_ell_facts` and feasibility, `k < q`, `s ≤ q`):
`b_(L_s) = 1-α-l_s ≥ 0` since `l_s ≤ 1-α`; `c_(L_s) = l_s ≥ 0`;
`l_(k+1) = l_k + α + d_k + r_k + e_k + f_k ≤ 1 - α` gives `r_k ≤ 1 - 2α`, so `b_(R) = 1-α-r ≥ 0`,
and `d_k + o_k = d_k + l_k + e_k ≤ l_(k+1) ≤ 1`, so `a_(O) = 4-d-o ≥ 3`. Use `linarith`. -/
theorem tri_alloc_nonneg {q : ℕ} {π : Params} (hπ : π.Feasible q) (i : Player (Lab q)) :
    0 ≤ alloc q π i := by
  obtain ⟨hrec, hb, _⟩ := tri_ell_facts hπ
  obtain ⟨hα, hl0, hdr, hsum⟩ := hπ
  obtain ⟨a, t⟩ := i
  rcases t with s | k | k
  · have h1 := hb s.val (Nat.lt_succ_iff.mp s.isLt)
    fin_cases a <;> simp [alloc] <;> linarith [h1.1, h1.2]
  · have hk1 := hb k.val (Nat.le_of_lt k.isLt)
    have hk2 := hb (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    have hr := hrec k.val
    obtain ⟨h1, h2, h3, h4⟩ := hdr k.val k.isLt
    fin_cases a <;> simp [alloc, Params.o] <;> linarith [hk1.1, hk1.2, hk2.1, hk2.2]
  · have hk1 := hb k.val (Nat.le_of_lt k.isLt)
    have hk2 := hb (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    have hr := hrec k.val
    obtain ⟨h1, h2, h3, h4⟩ := hdr k.val k.isLt
    fin_cases a <;> simp [alloc, Params.o] <;> linarith [hk1.1, hk1.2, hk2.1, hk2.2]

end TriMarket.Pilot
