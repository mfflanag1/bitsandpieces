import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L04_tri_ell_facts
import TreeCycle.Pilot.L05_tri_alloc_nonneg

/-!
# Pilot lemma L06: `tri_cover_weak`

Group: triangle. Difficulty guess: medium. Uses: `tri_ell_facts` (L04_tri_ell_facts), `tri_alloc_nonneg` (L05_tri_alloc_nonneg).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L06_tri_cover_weak.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:simplex`, 'Teams with a weak first player' (Table `tab:weak-cover`).

**Proof hint.** For weak first label the rows of `A`, `B` vanish, so the worth is `C(u,v) ∈ {0,1}`
(`simp [Market.worth, Mq, triA, triB]`). Case on `u, v` (`rcases u with s' | k' | k'` etc.)
and `split_ifs`. Worth 0: payoff ≥ 0 by `tri_alloc_nonneg`. The four worth-1 cases receive
`1` (`(L_s,L_s)`), `1` (`(R,R)`), `1 + l_(k+1) - r_k` (`(R_k, L_(k+1))`, and `r_k ≤ l_(k+1)` by the
recursion), `1 + e_k` (`(L_k, O_k)`, as `o_k = l_k + e_k`). The first player is paid `α` and the
`α` cancels against `b = 1 - α - …`. `simp [pay, alloc, Params.o]` then `linarith`. -/
theorem tri_cover_weak {q : ℕ} {π : Params} (hπ : π.Feasible q) :
    (∀ (s : Fin (q + 1)) (u v : Lab q),
        (Mq q).worth (Lab.L s, u, v) ≤ pay (alloc q π) (Lab.L s, u, v)) ∧
      ∀ (k : Fin q) (u v : Lab q),
        (Mq q).worth (Lab.R k, u, v) ≤ pay (alloc q π) (Lab.R k, u, v) := by
  obtain ⟨hrec, hb, _⟩ := tri_ell_facts hπ
  obtain ⟨hα, hl0, hdr, hsum⟩ := hπ
  have hL1 : ∀ s : Fin (q + 1), 0 ≤ π.ell s.val :=
    fun s => (hb s.val (Nat.lt_succ_iff.mp s.isLt)).1
  have hL2 : ∀ s : Fin (q + 1), π.ell s.val ≤ 1 - π.α :=
    fun s => (hb s.val (Nat.lt_succ_iff.mp s.isLt)).2
  have hOl : ∀ k : Fin q, 0 ≤ π.ell k.val := fun k => (hb k.val (Nat.le_of_lt k.isLt)).1
  have hOd : ∀ k : Fin q, 0 ≤ π.d k.val := fun k => (hdr k.val k.isLt).1
  have hR0 : ∀ k : Fin q, 0 ≤ π.r k.val := fun k => (hdr k.val k.isLt).2.1
  have hOe : ∀ k : Fin q, 0 ≤ π.e k.val := fun k => (hdr k.val k.isLt).2.2.1
  have hRr : ∀ k : Fin q, π.r k.val ≤ π.ell (k.val + 1) := by
    intro k
    rw [hrec k.val]
    obtain ⟨h1, h2, h3, h4⟩ := hdr k.val k.isLt
    linarith [hOl k]
  have hRa : ∀ k : Fin q, π.r k.val ≤ 1 - π.α := fun k =>
    le_trans (hRr k) (hb (k.val + 1) (Nat.succ_le_of_lt k.isLt)).2
  have hA1 : ∀ (s : Fin (q + 1)) (u : Lab q), triA (Lab.L s) u = 0 := fun s u => by
    cases u <;> rfl
  have hA2 : ∀ (k : Fin q) (u : Lab q), triA (Lab.R k) u = 0 := fun k u => by
    cases u <;> rfl
  have hB1 : ∀ (s : Fin (q + 1)) (v : Lab q), triB (Lab.L s) v = 0 := fun s v => by
    cases v <;> rfl
  have hB2 : ∀ (k : Fin q) (v : Lab q), triB (Lab.R k) v = 0 := fun k v => by
    cases v <;> rfl
  have hw : ∀ (x u v : Lab q), triA x u = 0 → triB x v = 0 →
      (Mq q).worth (x, u, v) = triC u v := by
    intro x u v h1 h2
    simp only [Market.worth, Mq, h1, h2, zero_add]
  have hmain : ∀ u v : Lab q, triC u v ≤ π.α + alloc q π (1, u) + alloc q π (2, v) := by
    intro u v
    rcases u with s1 | k1 | k1 <;> rcases v with s2 | k2 | k2
    · simp [triC, alloc]
      split_ifs with h
      · subst h; linarith
      · linarith [hL2 s1, hL1 s2]
    · simp [triC, alloc, Params.o]
      split_ifs with h
      · subst h; simp only [Fin.coe_castSucc]; linarith [hOe k2]
      · linarith [hL2 s1, hOl k2, hOe k2]
    · simp [triC, alloc]
      linarith [hL2 s1, hR0 k2]
    · simp [triC, alloc, Params.o]
      linarith [hOd k1, hL1 s2]
    · simp [triC, alloc, Params.o]
      linarith [hOd k1, hOl k2, hOe k2]
    · simp [triC, alloc]
      linarith [hOd k1, hR0 k2]
    · simp [triC, alloc, Params.o]
      split_ifs with h
      · subst h; simp only [Fin.val_succ]; linarith [hRr k1]
      · linarith [hRa k1, hL1 s2]
    · simp [triC, alloc, Params.o]
      linarith [hRa k1, hOl k2, hOe k2]
    · simp [triC, alloc]
      split_ifs with h
      · subst h; linarith
      · linarith [hRa k1, hR0 k2]
  refine ⟨fun s u v => ?_, fun k u v => ?_⟩
  · rw [hw _ _ _ (hA1 s u) (hB1 s v)]
    have hp : pay (alloc q π) (Lab.L s, u, v) = π.α + alloc q π (1, u) + alloc q π (2, v) := by
      simp [pay, alloc]
    rw [hp]
    exact hmain u v
  · rw [hw _ _ _ (hA2 k u) (hB2 k v)]
    have hp : pay (alloc q π) (Lab.R k, u, v) = π.α + alloc q π (1, u) + alloc q π (2, v) := by
      simp [pay, alloc]
    rw [hp]
    exact hmain u v

end TriMarket.Pilot
