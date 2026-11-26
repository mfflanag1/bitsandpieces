import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L04_tri_ell_facts
import TreeCycle.Pilot.L05_tri_alloc_nonneg

/-!
# Pilot lemma L07: `tri_cover_strong`

Group: triangle. Difficulty guess: hard. Uses: `tri_ell_facts` (L04_tri_ell_facts), `tri_alloc_nonneg` (L05_tri_alloc_nonneg).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L07_tri_cover_strong.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:simplex`, 'Teams with first player a_(O_s)' (Table `tab:strong-cover`).

**Proof hint.** `a_(O_k)` receives `4 - d_k - o_k ≥ 3`. `A(O_k,u) > 0` only for `u ∈ {O_k, R_k}` and
`B(O_k,v) > 0` only for `v ∈ {O_k, L_(k+1)}` (`L k.succ`); entries are ≤ 2 and `C ≤ 1`.
If one of the two entries is 0, worth ≤ 3 ≤ payoff (other players ≥ 0 by `tri_alloc_nonneg`).
Otherwise four cases with worths 4,4,4,5 and payoffs `4`, `4 + l_(k+1) - o_k`,
`5 - α - r_k - d_k`, `5 + f_k`. Use the recursion `l_(k+1) = l_k + α + d_k + r_k + e_k + f_k`,
`o_k = l_k + e_k`, `l_(k+1) ≤ 1 - α` (from `tri_ell_facts`) and nonnegativity of parameters.
Structure: `rcases u with s | k' | k' <;> rcases v with s' | k'' | k''`, `simp [Market.worth, Mq,
triA, triB, triC, pay, alloc, Params.o]`, `split_ifs`, `subst`, `linarith`. -/
theorem tri_cover_strong {q : ℕ} {π : Params} (hπ : π.Feasible q) (k : Fin q) (u v : Lab q) :
    (Mq q).worth (Lab.O k, u, v) ≤ pay (alloc q π) (Lab.O k, u, v) := by
  obtain ⟨hrec, hb, _⟩ := tri_ell_facts hπ
  obtain ⟨hα, hl0, hdr, hsum⟩ := hπ
  have hF5a : ∀ s : Fin (q + 1), 0 ≤ π.ell s.val :=
    fun s => (hb s.val (Nat.lt_succ_iff.mp s.isLt)).1
  have hF5b : ∀ s : Fin (q + 1), π.ell s.val ≤ 1 - π.α :=
    fun s => (hb s.val (Nat.lt_succ_iff.mp s.isLt)).2
  have hOl : ∀ k : Fin q, 0 ≤ π.ell k.val := fun k => (hb k.val (Nat.le_of_lt k.isLt)).1
  have hOd : ∀ k : Fin q, 0 ≤ π.d k.val := fun k => (hdr k.val k.isLt).1
  have hR0 : ∀ k : Fin q, 0 ≤ π.r k.val := fun k => (hdr k.val k.isLt).2.1
  have hOe : ∀ k : Fin q, 0 ≤ π.e k.val := fun k => (hdr k.val k.isLt).2.2.1
  have hOf : ∀ k : Fin q, 0 ≤ π.f k.val := fun k => (hdr k.val k.isLt).2.2.2
  have hEq : ∀ k : Fin q, π.ell (k.val + 1) =
      π.ell k.val + (π.α + π.d k.val + π.r k.val + π.e k.val + π.f k.val) :=
    fun k => hrec k.val
  have hK2 : ∀ k : Fin q, π.ell (k.val + 1) ≤ 1 - π.α :=
    fun k => (hb (k.val + 1) (Nat.succ_le_of_lt k.isLt)).2
  have hRa : ∀ k : Fin q, π.r k.val ≤ 1 - π.α := by
    intro k
    have h := hEq k
    linarith [hK2 k, hOl k, hOd k, hOe k, hOf k, hR0 k]
  have hD : ∀ k : Fin q, π.d k.val + π.ell k.val + π.e k.val ≤ 1 := by
    intro k
    have h := hEq k
    linarith [hK2 k, hR0 k, hOf k]
  rcases u with s1 | k1 | k1 <;> rcases v with s2 | k2 | k2
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs <;> linarith [hD k, hF5b s1, hF5a s2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs <;> linarith [hD k, hF5b s1, hOl k2, hOe k2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    linarith [hD k, hF5b s1, hR0 k2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs with hA hB
    · subst k1; subst s2
      simp only [Fin.val_succ]
      linarith [hEq k, hOe k, hR0 k, hOd k, hOf k, hα]
    all_goals linarith [hD k, hOd k1, hF5a s2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs with hA hB
    · subst k1; subst k2
      linarith
    all_goals linarith [hD k, hOd k1, hOl k2, hOe k2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs <;> linarith [hD k, hOd k1, hR0 k2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs with hA hB hC
    all_goals first
      | (subst k1; subst s2; simp only [Fin.val_succ];
         linarith [hEq k, hOd k, hOe k, hOf k, hR0 k, hα])
      | linarith [hD k, hRa k1, hF5a s2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs with hA hB
    · subst k1; subst k2
      linarith [hEq k, hK2 k, hOd k, hR0 k, hOe k, hOl k, hOf k, hα]
    all_goals linarith [hD k, hRa k1, hOl k2, hOe k2]
  · simp [Market.worth, Mq, triA, triB, triC, pay, alloc, Params.o]
    split_ifs <;> linarith [hD k, hRa k1, hR0 k2]

end TriMarket.Pilot
