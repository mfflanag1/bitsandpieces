import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L56_cyc_worth

/-!
# Gaps lemma L66: `cyc_matching`

Group: cycle. Difficulty guess: hard. Uses: `cyc_worth` (L56_cyc_worth).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L66_cyc_matching.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `lem:transfer`(c), iterated (paper l. 693–699, 724–730, 758–761): the extension `P'` of `P_q` is a matching of `2q` teams with shortfall `1`.

**Proof hint.** The teams of `P_q` (`Pq`) pairwise differ in all three coordinates (`N_k = (O k, R k, L k.succ)`, `E_k = (L k.castSucc, L k.castSucc, O k)`; `Fin.succ_inj`, `Fin.castSucc_inj`, constructors differ). `cycExt c t u ∈ {t.1, t.2.1, t.2.2}` at the same position for all `t`, so `cycP` is a matching. `cycExt c` is injective on teams (`hc`: `c 0, c 1, c 2` distinct), so `card = card (Pq q) = q + q` (`Finset.card_image_of_injective`, `Finset.card_union_of_disjoint`). Worth: `cyc_worth` at `cycExt c t` gives `(Mq q).worth t + n · Dcol t.2.2` (the sectors `c (k+2)` are neither `c 0` nor `c 1`); over `Pq`: worths `5·q + 1·q` and `Dcol` of `L k.succ` and `O k` is `2` (`Finset.sum_image`, `Finset.sum_union`). -/
theorem cyc_matching {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c) :
    GIsMatching (cycP q n c) ∧ (cycP q n c).card = 2 * q ∧
      ∑ t ∈ cycP q n c, (Mcyc q n c).worth t = 6 * (q : ℝ) + 4 * q * n := by
  classical
  haveI : Nonempty V := ⟨c 0⟩
  -- evaluation of the extension at the sectors c 0, c 1, and c j with j ≥ 2
  have hv0 : ∀ a : Team (Lab q), cycExt c a (c 0) = a.1 := by
    intro a; simp [cycExt]
  have hv1 : ∀ a : Team (Lab q), cycExt c a (c 1) = a.2.1 := by
    intro a
    have h10 : c 1 ≠ c 0 := by
      intro h
      have h' := congrArg Fin.val (hc h)
      change 1 % (n + 3) = 0 % (n + 3) at h'
      rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.zero_mod] at h'
      omega
    simp [cycExt, h10]
  have h2le : 2 ≤ (2 : Fin (n + 3)).val := by
    change 2 ≤ 2 % (n + 3)
    rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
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
  have h2v : ∀ a : Team (Lab q), cycExt c a (c 2) = a.2.2 := fun a => hv a 2 h2le
  -- pairs of distinct teams of P_q differ in all three coordinates
  have hcomp : ∀ a b : Team (Lab q), a ∈ Pq q → b ∈ Pq q → a ≠ b →
      a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2 := by
    intro a b ha hb hab
    simp only [Pq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases hb with ⟨k', rfl⟩ | ⟨k', rfl⟩ <;>
      by_cases hkk : k = k' <;>
      first
        | (subst hkk; exact absurd rfl hab)
        | simp [hkk]
  have hmatch : GIsMatching (cycP q n c) := by
    intro t ht t' ht' hne u
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht'
    have hab : a ≠ b := fun h => hne (by rw [h])
    obtain ⟨h1, h2, h3⟩ := hcomp a b ha hb hab
    unfold cycExt
    split_ifs <;> assumption
  -- the extension is injective, so P' has 2q teams
  have hinj : Set.InjOn (cycExt (q := q) (n := n) c) (Pq q : Set (Team (Lab q))) := by
    intro a _ b _ h
    have h0 := congrFun h (c 0)
    have h1 := congrFun h (c 1)
    have h2 := congrFun h (c 2)
    rw [hv0, hv0] at h0
    rw [hv1, hv1] at h1
    rw [h2v a, h2v b] at h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hN : Function.Injective (fun k : Fin q => (Lab.O k, Lab.R k, Lab.L k.succ)) := by
    intro k k' h
    have := congrArg (fun x : Team (Lab q) => x.1) h
    simpa using this
  have hE : Function.Injective (fun k : Fin q => (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k)) := by
    intro k k' h
    have := congrArg (fun x : Team (Lab q) => x.1) h
    simpa using this
  have hdisj : Disjoint (univ.image fun k : Fin q => (Lab.O k, Lab.R k, Lab.L k.succ))
      (univ.image fun k : Fin q => (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨k', hk'⟩ := hx'
    have := congrArg (fun x : Team (Lab q) => x.1) hk'
    simp at this
  have hPq : (Pq q).card = q + q := by
    rw [Pq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hN,
      Finset.card_image_of_injective _ hE, Finset.card_univ, Fintype.card_fin]
  have hcard : (cycP q n c).card = 2 * q := by
    rw [cycP, Finset.card_image_of_injOn hinj, hPq]
    ring
  -- worth of an extended team
  have hworth : ∀ a : Team (Lab q), (Mcyc q n c).worth (cycExt c a) =
      ((Mq q).worth a : ℝ) + n * Dcol a.2.2 := by
    intro a
    rw [cyc_worth, hv0, hv1, h2v a, hv a (Fin.last (n + 2)) (by simp)]
    have hterm : ∀ k : Fin n, (if cycExt c a (c ⟨k.val + 2, by omega⟩) =
        cycExt c a (c ⟨k.val + 3, by omega⟩) then Dcol (cycExt c a (c ⟨k.val + 2, by omega⟩)) else 0)
          = Dcol a.2.2 := by
      intro k
      rw [hv a ⟨k.val + 2, by omega⟩ (by show 2 ≤ k.val + 2; omega),
        hv a ⟨k.val + 3, by omega⟩ (by show 2 ≤ k.val + 3; omega), if_pos rfl]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold Market.worth Mq
    push_cast
    ring
  -- the worth of the two families of P_q
  have fN : ∀ k : Fin q, ((Mq q).worth (Lab.O k, Lab.R k, Lab.L k.succ) : ℝ) +
      n * Dcol (Lab.L k.succ) = 5 + 2 * n := by
    intro k
    simp [Market.worth, Mq, triA, triB, triC, Dcol]
    ring
  have fE : ∀ k : Fin q, ((Mq q).worth (Lab.L k.castSucc, Lab.L k.castSucc, Lab.O k) : ℝ) +
      n * Dcol (Lab.O k) = 1 + 2 * n := by
    intro k
    simp [Market.worth, Mq, triA, triB, triC, Dcol]
    ring
  have hsumW : ∑ t ∈ cycP q n c, (Mcyc q n c).worth t = 6 * (q : ℝ) + 4 * q * n := by
    rw [cycP, Finset.sum_image hinj]
    simp only [hworth]
    rw [Pq, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => hN h),
      Finset.sum_image (fun x _ y _ h => hE h)]
    simp only [fN, fE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨hmatch, hcard, hsumW⟩

end TriMarket.Gaps
