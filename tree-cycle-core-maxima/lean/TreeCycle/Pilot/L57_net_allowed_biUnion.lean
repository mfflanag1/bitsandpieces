import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L57: `net_allowed_biUnion`

Group: network. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L57_net_allowed_biUnion.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(b): the trades of a matching are an allowed set for every player.

**Proof hint.** Let `Ψ = Q.biUnion teamTrades` and `p = (k, j)`. A trade of `Ψ` sold by `p` comes from a team
`t ∈ Q` with `t k = j` at edge `k` (`k = s.castSucc`); a trade bought by `p` from a team with
`t k = j` at the edge before `k`. At most one team of `Q` has `t k = j` (`hQ`). If there is one,
`sells Ψ p = {(k, j, t (k+1))}` for `k ≠ last` and `buys Ψ p = {(k-1, t (k-1), j)}` for `k ≠ 0`,
so the counts are `(·,1)` in sector 1, `(1,·)` in sector `K`, `(1,1)` inside. If there is none, both
are empty. Use `Finset.card_le_one`, `Finset.card_eq_one`, `Finset.mem_biUnion`, `Finset.mem_image`. -/
theorem net_allowed_biUnion {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {Q : Finset (PTeam n J)}
    (hQ : PIsMatching Q) (p : PPlayer n J) : Allowed (Q.biUnion teamTrades) p := by
  have memΨ : ∀ t ∈ Q, ∀ s : Fin (n + 1),
      (s, t s.castSucc, t s.succ) ∈ Q.biUnion teamTrades := by
    intro t ht s
    refine Finset.mem_biUnion.2 ⟨t, ht, ?_⟩
    unfold teamTrades
    exact Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩
  have memΨ' : ∀ x ∈ Q.biUnion teamTrades,
      ∃ t ∈ Q, ∃ s : Fin (n + 1), x = (s, t s.castSucc, t s.succ) := by
    intro x hx
    obtain ⟨t, ht, hx2⟩ := Finset.mem_biUnion.1 hx
    unfold teamTrades at hx2
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx2
    exact ⟨t, ht, s, rfl⟩
  have uniq : ∀ (k : Fin (n + 2)) (j : J) (t : PTeam n J), t ∈ Q → t k = j →
      ∀ t' ∈ Q, t' k = j → t = t' := by
    intro k j t ht h1 t' ht' h2
    by_contra hne
    exact hQ t ht t' ht' hne k (h1.trans h2.symm)
  have sells_card : ∀ p : PPlayer n J, (sells (Q.biUnion teamTrades) p).card ≤ 1 := by
    intro p
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨hax, hap⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbx, hbp⟩ := Finset.mem_filter.1 hb
    obtain ⟨t, ht, s, rfl⟩ := memΨ' a hax
    obtain ⟨t', ht', s', rfl⟩ := memΨ' b hbx
    have hp1 : p.1 = s.castSucc := congrArg Prod.fst hap.symm
    have hp2 : p.2 = t s.castSucc := congrArg Prod.snd hap.symm
    have hq1 : p.1 = s'.castSucc := congrArg Prod.fst hbp.symm
    have hq2 : p.2 = t' s'.castSucc := congrArg Prod.snd hbp.symm
    have htt : t = t' := uniq p.1 p.2 t ht (by rw [hp1, hp2]) t' ht' (by rw [hq1, hq2])
    have hss : s = s' := Fin.castSucc_injective _ (hp1.symm.trans hq1)
    subst htt
    subst hss
    rfl
  have buys_card : ∀ p : PPlayer n J, (buys (Q.biUnion teamTrades) p).card ≤ 1 := by
    intro p
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨hax, hap⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbx, hbp⟩ := Finset.mem_filter.1 hb
    obtain ⟨t, ht, s, rfl⟩ := memΨ' a hax
    obtain ⟨t', ht', s', rfl⟩ := memΨ' b hbx
    have hp1 : p.1 = s.succ := congrArg Prod.fst hap.symm
    have hp2 : p.2 = t s.succ := congrArg Prod.snd hap.symm
    have hq1 : p.1 = s'.succ := congrArg Prod.fst hbp.symm
    have hq2 : p.2 = t' s'.succ := congrArg Prod.snd hbp.symm
    have htt : t = t' := uniq p.1 p.2 t ht (by rw [hp1, hp2]) t' ht' (by rw [hq1, hq2])
    have hss : s = s' := Fin.succ_injective _ (hp1.symm.trans hq1)
    subst htt
    subst hss
    rfl
  have sells_iff : ∀ p : PPlayer n J, p.1 ≠ Fin.last (n + 1) →
      ((sells (Q.biUnion teamTrades) p).Nonempty ↔ ∃ t ∈ Q, t p.1 = p.2) := by
    intro p hp
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hxΨ, hxp⟩ := Finset.mem_filter.1 hx
      obtain ⟨t, ht, s, rfl⟩ := memΨ' x hxΨ
      have hp1 : p.1 = s.castSucc := congrArg Prod.fst hxp.symm
      have hp2 : p.2 = t s.castSucc := congrArg Prod.snd hxp.symm
      exact ⟨t, ht, by rw [hp1, hp2]⟩
    · rintro ⟨t, ht, hte⟩
      have hv : p.1.val < n + 1 := by
        have h1 := p.1.isLt
        have h2 : p.1.val ≠ n + 1 := fun h' => hp (Fin.ext (by rw [Fin.val_last]; exact h'))
        omega
      obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1), s.castSucc = p.1 := ⟨⟨p.1.val, hv⟩, Fin.ext rfl⟩
      refine ⟨(s, t s.castSucc, t s.succ), Finset.mem_filter.2 ⟨memΨ t ht s, ?_⟩⟩
      show (s.castSucc, t s.castSucc) = p
      rw [hs, hte]
  have buys_iff : ∀ p : PPlayer n J, p.1 ≠ 0 →
      ((buys (Q.biUnion teamTrades) p).Nonempty ↔ ∃ t ∈ Q, t p.1 = p.2) := by
    intro p hp
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hxΨ, hxp⟩ := Finset.mem_filter.1 hx
      obtain ⟨t, ht, s, rfl⟩ := memΨ' x hxΨ
      have hp1 : p.1 = s.succ := congrArg Prod.fst hxp.symm
      have hp2 : p.2 = t s.succ := congrArg Prod.snd hxp.symm
      exact ⟨t, ht, by rw [hp1, hp2]⟩
    · rintro ⟨t, ht, hte⟩
      have hv : 0 < p.1.val := by
        have h2 : p.1.val ≠ 0 := fun h' => hp (Fin.ext (by rw [Fin.val_zero]; exact h'))
        omega
      have hlt : p.1.val - 1 < n + 1 := by
        have := p.1.isLt
        omega
      obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1), s.succ = p.1 :=
        ⟨⟨p.1.val - 1, hlt⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
      refine ⟨(s, t s.castSucc, t s.succ), Finset.mem_filter.2 ⟨memΨ t ht s, ?_⟩⟩
      show (s.succ, t s.succ) = p
      rw [hs, hte]
  unfold Allowed
  by_cases h0 : p.1 = 0
  · rw [if_pos h0]
    exact sells_card p
  · rw [if_neg h0]
    by_cases hl : p.1 = Fin.last (n + 1)
    · rw [if_pos hl]
      exact buys_card p
    · rw [if_neg hl]
      by_cases hE : ∃ t ∈ Q, t p.1 = p.2
      · right
        have hsn := (sells_iff p hl).2 hE
        have hbn := (buys_iff p h0).2 hE
        have h1 := Finset.card_pos.2 hsn
        have h2 := Finset.card_pos.2 hbn
        have h3 := sells_card p
        have h4 := buys_card p
        exact ⟨by omega, by omega⟩
      · left
        have hs0 : (sells (Q.biUnion teamTrades) p).card = 0 :=
          Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1
            (fun hne => hE ((sells_iff p hl).1 hne)))
        have hb0 : (buys (Q.biUnion teamTrades) p).card = 0 :=
          Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1
            (fun hne => hE ((buys_iff p h0).1 hne)))
        exact ⟨hb0, hs0⟩

end TriMarket.Pilot
