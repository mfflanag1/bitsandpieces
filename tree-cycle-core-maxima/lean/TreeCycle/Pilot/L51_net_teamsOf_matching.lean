import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L51: `net_teamsOf_matching`

Group: network. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L51_net_teamsOf_matching.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

private lemma sells_card_le {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Ψ : Finset (Trade n J)} {p : PPlayer n J} (h : Allowed Ψ p) (hp : p.1 ≠ Fin.last (n + 1)) :
    (sells Ψ p).card ≤ 1 := by
  unfold Allowed at h
  by_cases h0 : p.1 = 0
  · rw [if_pos h0] at h; exact h
  · rw [if_neg h0, if_neg hp] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma buys_card_le {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Ψ : Finset (Trade n J)} {p : PPlayer n J} (h : Allowed Ψ p) (hp : p.1 ≠ 0) :
    (buys Ψ p).card ≤ 1 := by
  unfold Allowed at h
  rw [if_neg hp] at h
  by_cases hl : p.1 = Fin.last (n + 1)
  · rw [if_pos hl] at h; exact h
  · rw [if_neg hl] at h
    rcases h with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

private lemma fwd_step {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Ψ : Finset (Trade n J)} (h : ∀ p, Allowed Ψ p) {t t' : PTeam n J}
    (ht : t ∈ teamsOf Ψ) (ht' : t' ∈ teamsOf Ψ) (s : Fin (n + 1))
    (he : t s.castSucc = t' s.castSucc) : t s.succ = t' s.succ := by
  have h1 : (s, t s.castSucc, t s.succ) ∈ Ψ := (Finset.mem_filter.1 ht).2 s
  have h2 : (s, t' s.castSucc, t' s.succ) ∈ Ψ := (Finset.mem_filter.1 ht').2 s
  have hc := sells_card_le (h (s.castSucc, t s.castSucc)) (Fin.castSucc_lt_last s).ne
  have m1 : (s, t s.castSucc, t s.succ) ∈ sells Ψ (s.castSucc, t s.castSucc) :=
    Finset.mem_filter.2 ⟨h1, rfl⟩
  have m2 : (s, t' s.castSucc, t' s.succ) ∈ sells Ψ (s.castSucc, t s.castSucc) := by
    refine Finset.mem_filter.2 ⟨h2, ?_⟩
    show (s.castSucc, t' s.castSucc) = (s.castSucc, t s.castSucc)
    rw [he]
  exact congrArg (fun x : Trade n J => x.2.2) (Finset.card_le_one.1 hc _ m1 _ m2)

private lemma bwd_step {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Ψ : Finset (Trade n J)} (h : ∀ p, Allowed Ψ p) {t t' : PTeam n J}
    (ht : t ∈ teamsOf Ψ) (ht' : t' ∈ teamsOf Ψ) (s : Fin (n + 1))
    (he : t s.succ = t' s.succ) : t s.castSucc = t' s.castSucc := by
  have h1 : (s, t s.castSucc, t s.succ) ∈ Ψ := (Finset.mem_filter.1 ht).2 s
  have h2 : (s, t' s.castSucc, t' s.succ) ∈ Ψ := (Finset.mem_filter.1 ht').2 s
  have hc := buys_card_le (h (s.succ, t s.succ)) (Fin.succ_ne_zero s)
  have m1 : (s, t s.castSucc, t s.succ) ∈ buys Ψ (s.succ, t s.succ) :=
    Finset.mem_filter.2 ⟨h1, rfl⟩
  have m2 : (s, t' s.castSucc, t' s.succ) ∈ buys Ψ (s.succ, t s.succ) := by
    refine Finset.mem_filter.2 ⟨h2, ?_⟩
    show (s.succ, t' s.succ) = (s.succ, t s.succ)
    rw [he]
  exact congrArg (fun x : Trade n J => x.2.1) (Finset.card_le_one.1 hc _ m1 _ m2)

/-- Proof of `lem:network`(b): if every player is on an allowed set, the chains of trades are disjoint teams.

**Proof hint.** Let `t, t' ∈ teamsOf Ψ` with `t k = t' k` for some `k`; show `t = t'` (contrapositive of the goal).
Forward step: for an edge `s` with `t s.castSucc = t' s.castSucc`, the trades `(s, t s.cs, t s.succ)`
and `(s, t' s.cs, t' s.succ)` are both in `sells Ψ (s.castSucc, t s.cs)`, which has at most one
element (`Allowed`: sector 0 `≤ 1`; interior `0` or `1`; `s.castSucc ≠ last`), so
`t s.succ = t' s.succ` (`Finset.card_le_one`). Backward step: likewise with `buys Ψ (s.succ, ·)`
(`s.succ ≠ 0`; last `≤ 1`; interior). Then induction on the distance from `k`
(e.g. prove `∀ m, t ⟨m,_⟩ = t' ⟨m,_⟩` by induction upward from `k` and downward from `k`). -/
theorem net_teamsOf_matching {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {Ψ : Finset (Trade n J)}
    (h : ∀ p, Allowed Ψ p) : PIsMatching (teamsOf Ψ) := by
  unfold PIsMatching
  intro t ht t' ht' hne k hk
  have hk2 := k.isLt
  have adjU : ∀ a b : Fin (n + 2), a.val + 1 = b.val → t a = t' a → t b = t' b := by
    intro a b hab ha
    have hb := b.isLt
    obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1), s.val = a.val := ⟨⟨a.val, by omega⟩, rfl⟩
    have hs1 : s.castSucc = a := Fin.ext (by rw [Fin.coe_castSucc, hs])
    have hs2 : s.succ = b := Fin.ext (by rw [Fin.val_succ, hs]; omega)
    have := fwd_step h ht ht' s (by rw [hs1]; exact ha)
    rw [hs2] at this
    exact this
  have adjD : ∀ a b : Fin (n + 2), b.val + 1 = a.val → t a = t' a → t b = t' b := by
    intro a b hab ha
    have ha2 := a.isLt
    obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1), s.val = b.val := ⟨⟨b.val, by omega⟩, rfl⟩
    have hs1 : s.castSucc = b := Fin.ext (by rw [Fin.coe_castSucc, hs])
    have hs2 : s.succ = a := Fin.ext (by rw [Fin.val_succ, hs]; omega)
    have := bwd_step h ht ht' s (by rw [hs2]; exact ha)
    rw [hs1] at this
    exact this
  have up : ∀ d : ℕ, ∀ j : Fin (n + 2), k.val + d = j.val → t j = t' j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = k := Fin.ext (by omega)
      rw [this]; exact hk
    | succ d ih =>
      intro j hj
      have hj2 := j.isLt
      have h1 := ih ⟨j.val - 1, by omega⟩ (by show k.val + d = j.val - 1; omega)
      exact adjU ⟨j.val - 1, by omega⟩ j (by show j.val - 1 + 1 = j.val; omega) h1
  have down : ∀ d : ℕ, ∀ j : Fin (n + 2), j.val + d = k.val → t j = t' j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = k := Fin.ext (by omega)
      rw [this]; exact hk
    | succ d ih =>
      intro j hj
      have hj2 := j.isLt
      have h1 := ih ⟨j.val + 1, by omega⟩ (by show j.val + 1 + d = k.val; omega)
      exact adjD ⟨j.val + 1, by omega⟩ j rfl h1
  have all : ∀ j : Fin (n + 2), t j = t' j := by
    intro j
    have hj2 := j.isLt
    rcases le_total k.val j.val with h1 | h1
    · exact up (j.val - k.val) j (by omega)
    · exact down (k.val - j.val) j (by omega)
  exact hne (funext all)

end TriMarket.Pilot
