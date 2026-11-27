import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L54_lab_card
import TreeCycle.Gaps.L45_gm_sum_biUnion
import TreeCycle.Gaps.L66_cyc_matching

/-!
# Gaps lemma L67: `cyc_unmatched`

Group: cycle. Difficulty guess: hard. Uses: `lab_card` (L54_lab_card), `gm_sum_biUnion` (L45_gm_sum_biUnion), `cyc_matching` (L66_cyc_matching).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L67_cyc_unmatched.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `lem:transfer`(c), iterated (paper l. 758–761): `P'` leaves `K(q+1)` players unmatched, among them `c_(L_0)` and the `2q+2` players of `U_q` in sectors 2 and 3.

**Proof hint.** Card: `|univ| = K(3q+1)` (`lab_card`-style computation, `Fintype.card_prod`); `|P'.biUnion gmembers| = ∑_(t ∈ P') |gmembers t| = 2q·K` (`Finset.card_biUnion` with the disjointness from `cyc_matching`, `gmembers` has card `K` by `Finset.card_image_of_injective`); `Finset.card_sdiff`. Membership: `(u, j) ∉ P'.biUnion gmembers ↔ ∀ t ∈ P', t u ≠ j`; `cycExt c t (c 2) = t.2.2 ∈ {L k.succ, O k}`, `cycExt c t (c 1) = t.2.1 ∈ {R k, L k.castSucc}` (using `hc` to evaluate the `if`s), which avoid `L 0`, `R k`, `O k`, `L (Fin.last q)` (`Fin.succ_ne_zero`, `Fin.castSucc_lt_last`). -/
theorem cyc_unmatched {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c) :
    (univ \ (cycP q n c).biUnion gmembers).card = Fintype.card V * (q + 1) ∧
      (c 2, Lab.L 0) ∈ univ \ (cycP q n c).biUnion gmembers ∧
      (c 1, Lab.L (Fin.last q)) ∈ univ \ (cycP q n c).biUnion gmembers ∧
      ∀ k : Fin q, (c 1, Lab.O k) ∈ univ \ (cycP q n c).biUnion gmembers ∧
        (c 2, Lab.R k) ∈ univ \ (cycP q n c).biUnion gmembers := by
  classical
  haveI : Nonempty V := ⟨c 0⟩
  have hmatch := (cyc_matching (q := q) (n := n) (c := c) hc).1
  have hcardP := (cyc_matching (q := q) (n := n) (c := c) hc).2.1
  -- evaluation of the extension at c 0, c 1, c 2
  have hv : ∀ (a : Team (Lab q)) (j : Fin (n + 3)), 2 ≤ j.val → cycExt c a (c j) = a.2.2 := by
    intro a j hj
    have hj0 : c j ≠ c 0 := by
      intro h
      have h' := congrArg Fin.val (hc h)
      change j.val = 0 % (n + 3) at h'
      rw [Nat.zero_mod] at h'
      omega
    have hj1 : c j ≠ c 1 := by
      intro h
      have h' := congrArg Fin.val (hc h)
      change j.val = 1 % (n + 3) at h'
      rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at h'
      omega
    simp [cycExt, hj0, hj1]
  have hv1 : ∀ a : Team (Lab q), cycExt c a (c 1) = a.2.1 := by
    intro a
    have h10 : c 1 ≠ c 0 := by
      intro h
      have h' := congrArg Fin.val (hc h)
      change 1 % (n + 3) = 0 % (n + 3) at h'
      rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.zero_mod] at h'
      omega
    simp [cycExt, h10]
  -- the sectors c 1 and c 2 of every team of P'
  have F2 : ∀ t ∈ cycP q n c, t (c 2) ≠ Lab.L 0 ∧ ∀ k : Fin q, t (c 2) ≠ Lab.R k := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    have h2le : 2 ≤ (2 : Fin (n + 3)).val := by
      change 2 ≤ 2 % (n + 3)
      rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
    rw [hv a 2 h2le]
    simp only [Pq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp
  have F1 : ∀ t ∈ cycP q n c, t (c 1) ≠ Lab.L (Fin.last q) ∧ ∀ k : Fin q, t (c 1) ≠ Lab.O k := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    rw [hv1 a]
    simp only [Pq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    have hlt : ∀ k : Fin q, Fin.castSucc k ≠ Fin.last q := fun k => (Fin.castSucc_lt_last k).ne
    rcases ha with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [hlt]
  -- (u, x) is unmatched as soon as no team of P' puts x in sector u
  have hnot : ∀ (u : V) (x : Lab q), (∀ t ∈ cycP q n c, t u ≠ x) →
      (u, x) ∈ univ \ (cycP q n c).biUnion gmembers := by
    intro u x h
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hm => ?_⟩
    obtain ⟨t, ht, hm'⟩ := Finset.mem_biUnion.1 hm
    obtain ⟨w, _, hw⟩ := Finset.mem_image.1 hm'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    exact h t ht rfl
  refine ⟨?_, hnot _ _ (fun t ht => (F2 t ht).1), hnot _ _ (fun t ht => (F1 t ht).1),
    fun k => ⟨hnot _ _ (fun t ht => (F1 t ht).2 k), hnot _ _ (fun t ht => (F2 t ht).2 k)⟩⟩
  -- cardinality
  have hgcard : ∀ t : V → Lab q, (gmembers t).card = Fintype.card V := by
    intro t
    unfold gmembers
    rw [Finset.card_image_of_injective _ (fun u u' h => congrArg Prod.fst h), Finset.card_univ]
  have hdisj : ∀ t ∈ cycP q n c, ∀ t' ∈ cycP q n c, t ≠ t' → Disjoint (gmembers t) (gmembers t') := by
    intro t ht t' ht' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, _, hw⟩ := Finset.mem_image.1 hx'
    obtain ⟨rfl, hw2⟩ := Prod.mk.inj hw
    exact hmatch t ht t' ht' hne _ hw2.symm
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod, lab_card,
    Finset.card_biUnion hdisj]
  simp only [hgcard, Finset.sum_const, hcardP, smul_eq_mul]
  rw [show Fintype.card V * (3 * q + 1) = 2 * q * Fintype.card V + Fintype.card V * (q + 1) by ring]
  exact Nat.add_sub_cancel_left _ _

end TriMarket.Gaps
