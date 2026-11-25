import GoldbachObstruction.Wheel

/-!
# The wheel model at every even `n ≥ 516`

Source: `campaigns/prime-first-lower-2026-11-19/model/ROUGH_UNIFORM.md`, section
"An explicit construction from n=516 onward".

For even `n ≥ 516` and any `M ≥ n`, let `P` be the primes in `[1, M]`.  Delete the
representative in `S_n = [n/4, n/2] ∪ (3n/4, n)` of every prime pair at `n`, and insert the
representative in `S_n` of equally many off-diagonal `BB` orbits.  `wheel_model` proves that
the resulting set `A` has assertions 1 and 2 of the source with the least-factor interval
replaced by `{3, 5, 7}`, and that its literal reflected test equals `T_*(n)`.
-/

namespace GoldbachObstruction.Wheel

open Finset
open scoped ArithmeticFunction.Omega

/-- The primes in `[1, M]`. -/
def primesUpTo (M : ℕ) : Finset ℕ := (range (M + 1)).filter Nat.Prime

/-- `x ∈ S_n = [n/4, n/2] ∪ (3n/4, n)`. -/
def InS (n x : ℕ) : Prop := (n ≤ 4 * x ∧ 2 * x ≤ n) ∨ (3 * n < 4 * x ∧ x < n)

instance (n : ℕ) : DecidablePred (InS n) := fun x => by unfold InS; infer_instance

/-- A composite whose least prime factor is `3`, `5` or `7`. -/
def WheelComposite (x : ℕ) : Prop := 1 < x ∧ ¬ x.Prime ∧ x.minFac ∈ ({3, 5, 7} : Finset ℕ)

/-- The literal reflected test
`V_lit(n, A) = Σ_{n/4 ≤ a < n/2} 1_A(a) 1_{P^-(n-a) > (2n/3)^{1/3}} 1_{Ω(n-a) odd}`;
`P^-(m) > (2n/3)^{1/3}` is written `2n < 3 P^-(m)^3`. -/
def Vlit (n : ℕ) (A : Finset ℕ) : ℕ :=
  ((range n).filter (fun a => n ≤ 4 * a ∧ 2 * a < n ∧ a ∈ A ∧
    2 * n < 3 * (n - a).minFac ^ 3 ∧ Odd (Ω (n - a)))).card

/-- `T_*(n)`: ordinary prime-to-three-prime rows `n/4 ≤ a < n/2`, `a` prime, `Ω(n - a) = 3`,
`P^-(n - a) > (2n/3)^{1/3}`. -/
def Tstar (n : ℕ) : ℕ :=
  ((range n).filter (fun a => n ≤ 4 * a ∧ 2 * a < n ∧ a.Prime ∧
    2 * n < 3 * (n - a).minFac ^ 3 ∧ Ω (n - a) = 3)).card

lemma minFac_of_inB {x : ℕ} (h : InB x) : x.minFac ∈ ({3, 5, 7} : Finset ℕ) := by
  obtain ⟨hodd, h1, -, hd⟩ := h
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have h2 : x.minFac ≠ 2 := by
    intro h
    have := Nat.minFac_dvd x
    rw [h] at this
    omega
  have hle : x.minFac ≤ 7 := by
    rcases hd with hd | hd | hd
    · exact (Nat.minFac_le_of_dvd (by norm_num) hd).trans (by norm_num)
    · exact (Nat.minFac_le_of_dvd (by norm_num) hd).trans (by norm_num)
    · exact Nat.minFac_le_of_dvd (by norm_num) hd
  have hge := hp.two_le
  simp only [mem_insert, mem_singleton]
  interval_cases h : x.minFac <;> first | omega | (exfalso; norm_num at hp)

lemma wheelComposite_of_inB {x : ℕ} (h : InB x) : WheelComposite x :=
  ⟨h.2.1, h.2.2.1, minFac_of_inB h⟩

/-- `minFac(m)^k ≤ m` when `k ≤ Ω(m)`. -/
lemma minFac_pow_le {m k : ℕ} (hm : m ≠ 0) (hk : k ≤ Ω m) : m.minFac ^ k ≤ m := by
  rw [ArithmeticFunction.cardFactors_apply] at hk
  have hall : ∀ p ∈ m.primeFactorsList, m.minFac ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  calc m.minFac ^ k ≤ m.minFac ^ m.primeFactorsList.length :=
        Nat.pow_le_pow_right (Nat.minFac_pos m) hk
    _ ≤ m.primeFactorsList.prod := List.pow_card_le_prod _ _ hall
    _ = m := Nat.prod_primeFactorsList hm

/-! ### Deletion and insertion sites -/

/-- Deletions: the `S_n` representative of every prime pair. -/
def delSet (n : ℕ) : Finset ℕ := (range n).filter (fun x => InS n x ∧ x.Prime ∧ (n - x).Prime)

/-- Insertion sites: the `S_n` representative of every off-diagonal `BB` orbit. -/
def siteSet (n : ℕ) : Finset ℕ :=
  (range n).filter (fun x => InS n x ∧ 2 * x ≠ n ∧ InB x ∧ InB (n - x))

/-- The representative map from `{x : 2x ≤ n}` to `S_n` and back. -/
def toS (n x : ℕ) : ℕ := if n ≤ 4 * x then x else n - x
def fromS (n y : ℕ) : ℕ := if 2 * y ≤ n then y else n - y

lemma card_delSet {n : ℕ} (h1 : 516 ≤ n) : (delSet n).card = primePairs n := by
  symm
  refine card_nbij' (toS n) (fromS n) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [delSet, coe_filter, mem_range, Set.mem_setOf_eq, InS] at hp ⊢
    obtain ⟨-, hp2, hpp, hqp⟩ := hp
    have := hpp.two_le
    have := hqp.two_le
    unfold toS
    split_ifs with h
    · exact ⟨by omega, Or.inl ⟨h, hp2⟩, hpp, hqp⟩
    · rw [show n - (n - p) = p by omega]
      exact ⟨by omega, Or.inr ⟨by omega, by omega⟩, hqp, hpp⟩
  · intro y hy
    simp only [delSet, coe_filter, mem_range, Set.mem_setOf_eq, InS] at hy ⊢
    obtain ⟨hy1, hy2, hyp, hqp⟩ := hy
    unfold fromS
    split_ifs with h
    · exact ⟨by omega, h, hyp, hqp⟩
    · rw [show n - (n - y) = y by omega]
      exact ⟨by omega, by omega, hqp, hyp⟩
  · intro p hp
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hp
    have := hp.2.2.1.two_le
    unfold toS fromS
    split_ifs <;> omega
  · intro y hy
    simp only [delSet, coe_filter, mem_range, Set.mem_setOf_eq, InS] at hy
    unfold toS fromS
    split_ifs <;> omega

lemma card_siteSet {n : ℕ} (h1 : 516 ≤ n) : (siteSet n).card = bbOrbits n := by
  symm
  refine card_nbij' (toS n) (fromS n) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [siteSet, coe_filter, mem_range, Set.mem_setOf_eq, InS] at hp ⊢
    obtain ⟨-, hp2, hb1, hb2⟩ := hp
    have := hb1.2.1
    have := hb2.2.1
    unfold toS
    split_ifs with h
    · exact ⟨by omega, Or.inl ⟨h, by omega⟩, by omega, hb1, hb2⟩
    · rw [show n - (n - p) = p by omega]
      exact ⟨by omega, Or.inr ⟨by omega, by omega⟩, by omega, hb2, hb1⟩
  · intro y hy
    simp only [siteSet, coe_filter, mem_range, Set.mem_setOf_eq, InS] at hy ⊢
    obtain ⟨hy1, hy2, hy3, hb1, hb2⟩ := hy
    have := hb1.2.1
    unfold fromS
    split_ifs with h
    · exact ⟨by omega, by omega, hb1, hb2⟩
    · rw [show n - (n - y) = y by omega]
      exact ⟨by omega, by omega, hb2, hb1⟩
  · intro p hp
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hp
    have := hp.2.2.1.2.1
    unfold toS fromS
    split_ifs <;> omega
  · intro y hy
    simp only [siteSet, coe_filter, mem_range, Set.mem_setOf_eq, InS] at hy
    unfold toS fromS
    split_ifs <;> omega

/-! ### The model -/

/-- **The wheel model at every even `n ≥ 516`.**  For every `M ≥ n`, with `P` the primes in
`[1, M]`, there is `A ⊆ [1, M]` such that
1. `|A| = |P|` and `A` has no pair at `n`; `A` deletes exactly `d(n)` primes, one endpoint of
   each prime pair (the minimum), and inserts exactly `d(n)` composites; all changed labels lie
   in `S_n = [n/4, n/2] ∪ (3n/4, n)`;
2. every insertion and its reflection are composites with least prime factor in `{3, 5, 7}`,
   and both labels of every orbit touching a composite with least prime factor outside
   `{3, 5, 7}` are preserved;
3. the literal reflected test equals `T_*(n)`. -/
theorem wheel_model {n M : ℕ} (h1 : 516 ≤ n) (h2 : n % 2 = 0) (hM : n ≤ M) :
    ∃ A : Finset ℕ,
      A.card = (primesUpTo M).card ∧ (∀ x ∈ A, 0 < x ∧ x ≤ M) ∧
      (∀ a ∈ A, ∀ b ∈ A, a + b ≠ n) ∧
      (primesUpTo M \ A).card = primePairs n ∧
      (∀ x ∈ primesUpTo M \ A, x < n ∧ InS n x ∧ (n - x).Prime) ∧
      (∀ p, p < n → p.Prime → (n - p).Prime →
        (p ∈ primesUpTo M \ A ∨ n - p ∈ primesUpTo M \ A) ∧
        (2 * p ≠ n → ¬ (p ∈ primesUpTo M \ A ∧ n - p ∈ primesUpTo M \ A))) ∧
      (A \ primesUpTo M).card = primePairs n ∧
      (∀ x ∈ A \ primesUpTo M, x < n ∧ InS n x ∧ WheelComposite x ∧ WheelComposite (n - x)) ∧
      (∀ x, x < n → 1 < x → ¬ x.Prime → x.minFac ∉ ({3, 5, 7} : Finset ℕ) →
        (x ∈ A ↔ x ∈ primesUpTo M) ∧ (n - x ∈ A ↔ n - x ∈ primesUpTo M)) ∧
      Vlit n A = Tstar n := by
  set P := primesUpTo M with hPdef
  set D := delSet n with hDdef
  have hle : D.card ≤ (siteSet n).card := by
    rw [card_delSet h1, card_siteSet h1]
    have := primePairs_add_seven_le h1 h2
    omega
  obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hle
  refine ⟨(P \ D) ∪ I, ?_⟩
  -- basic membership facts
  have memP : ∀ x, x ∈ P ↔ x ≤ M ∧ x.Prime := by
    intro x; simp only [hPdef, primesUpTo, mem_filter, mem_range, Nat.lt_add_one_iff]
  have memD : ∀ x, x ∈ D ↔ x < n ∧ InS n x ∧ x.Prime ∧ (n - x).Prime := by
    intro x; simp only [hDdef, delSet, mem_filter, mem_range]
  have memI : ∀ x ∈ I, x < n ∧ InS n x ∧ 2 * x ≠ n ∧ InB x ∧ InB (n - x) := by
    intro x hx
    have := hIsub hx
    simp only [siteSet, mem_filter, mem_range] at this
    exact this
  have hDP : D ⊆ P := by
    intro x hx
    rw [memD] at hx
    rw [memP]
    exact ⟨by omega, hx.2.2.1⟩
  have hIP : ∀ x ∈ I, x ∉ P := by
    intro x hx hxP
    exact (memI x hx).2.2.2.1.2.2.1 ((memP x).mp hxP).2
  have hdel : P \ ((P \ D) ∪ I) = D := by
    ext x
    simp only [mem_sdiff, mem_union, not_or, not_and, not_not]
    constructor
    · rintro ⟨hx, h, -⟩; exact h hx
    · intro hx; exact ⟨hDP hx, fun _ => hx, fun hxI => hIP x hxI (hDP hx)⟩
  have hins : ((P \ D) ∪ I) \ P = I := by
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd h.1 hx
      · exact h
    · intro hx; exact ⟨Or.inr hx, hIP x hx⟩
  -- the reflection of a deletion is not inserted, etc.
  have hcard : ((P \ D) ∪ I).card = P.card := by
    rw [card_union_of_disjoint, card_sdiff_of_subset hDP, hIcard]
    · have := card_le_card hDP; omega
    · rw [disjoint_left]
      intro x hx hxI
      exact hIP x hxI (mem_sdiff.mp hx).1
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- support in `[1, M]`
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · have := (memP x).mp (mem_sdiff.mp hx).1
      exact ⟨this.2.pos, this.1⟩
    · have hx' := memI x hx
      have hxn := hx'.1
      have hx1 := hx'.2.2.2.1.2.1
      exact ⟨by omega, by omega⟩
  -- no pair at `n`
  · intro a ha c hc hac
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hc with hc | hc
    · -- two surviving primes: their `S_n` representative was deleted
      have hpa := ((memP a).mp (mem_sdiff.mp ha).1).2
      have hpc := ((memP c).mp (mem_sdiff.mp hc).1).2
      have := hpa.two_le
      have := hpc.two_le
      by_cases hS : InS n a
      · exact (mem_sdiff.mp ha).2 ((memD a).mpr ⟨by omega, hS, hpa, by rwa [show n - a = c by omega]⟩)
      · have hSc : InS n c := by unfold InS at hS ⊢; omega
        exact (mem_sdiff.mp hc).2
          ((memD c).mpr ⟨by omega, hSc, hpc, by rwa [show n - c = a by omega]⟩)
    · have := (memI c hc).2.2.2.2
      rw [show n - c = a by omega] at this
      exact this.2.2.1 ((memP a).mp (mem_sdiff.mp ha).1).2
    · have := (memI a ha).2.2.2.2
      rw [show n - a = c by omega] at this
      exact this.2.2.1 ((memP c).mp (mem_sdiff.mp hc).1).2
    · have ha' := memI a ha
      have hc' := memI c hc
      unfold InS at ha' hc'
      omega
  -- number of deletions
  · rw [hdel, card_delSet h1]
  -- deletions lie in `S_n` and have prime reflection
  · intro x hx
    rw [hdel, memD] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  -- exactly one endpoint of each prime pair
  · intro p hp hpp hqp
    rw [hdel, memD, memD, show n - (n - p) = p by omega]
    have := hpp.two_le
    have := hqp.two_le
    constructor
    · by_cases hS : InS n p
      · exact Or.inl ⟨hp, hS, hpp, hqp⟩
      · refine Or.inr ⟨by omega, ?_, hqp, hpp⟩
        unfold InS at hS ⊢; omega
    · intro hne hboth
      have := hboth.1.2.1
      have := hboth.2.2.1
      unfold InS at *
      omega
  -- number of insertions
  · rw [hins, hIcard, card_delSet h1]
  -- insertions
  · intro x hx
    rw [hins] at hx
    have := memI x hx
    exact ⟨this.1, this.2.1, wheelComposite_of_inB this.2.2.2.1,
      wheelComposite_of_inB this.2.2.2.2⟩
  -- protected orbits
  · intro x hx hx1 hxp hmf
    have hxB : ¬ InB x := fun h => hmf (minFac_of_inB h)
    constructor
    · constructor
      · intro h
        rcases mem_union.mp h with h | h
        · exact (mem_sdiff.mp h).1
        · exact absurd (memI x h).2.2.2.1 hxB
      · intro h; exact absurd ((memP x).mp h).2 hxp
    · constructor
      · intro h
        rcases mem_union.mp h with h | h
        · exact (mem_sdiff.mp h).1
        · have := (memI _ h).2.2.2.2
          rw [show n - (n - x) = x by omega] at this
          exact absurd this hxB
      · intro h
        refine mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h, fun hD => ?_⟩))
        have := ((memD _).mp hD).2.2.2
        rw [show n - (n - x) = x by omega] at this
        exact hxp this
  -- the reflected test
  · unfold Vlit Tstar
    congr 1
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨ha, h4, h2a, hA, hmf, hodd⟩
      refine ⟨ha, h4, h2a, ?_, hmf, ?_⟩
      · rcases mem_union.mp hA with h | h
        · exact ((memP a).mp (mem_sdiff.mp h).1).2
        · -- an inserted label reflects to a multiple of `3`, `5` or `7`
          exfalso
          have := minFac_of_inB (memI a h).2.2.2.2
          simp only [mem_insert, mem_singleton] at this
          rcases this with h' | h' | h' <;> rw [h'] at hmf <;> omega
      · rcases mem_union.mp hA with h | h
        · have hap := ((memP a).mp (mem_sdiff.mp h).1).2
          have hnp : ¬ (n - a).Prime := fun hq =>
            (mem_sdiff.mp h).2 ((memD a).mpr ⟨ha, Or.inl ⟨h4, by omega⟩, hap, hq⟩)
          have hne1 : Ω (n - a) ≠ 1 := fun h => hnp
            (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
          -- `P^-(n - a) ≥ 8`, so four prime factors would exceed `n`
          have hmf8 : 8 ≤ (n - a).minFac := by
            by_contra hlt
            push Not at hlt
            have : (n - a).minFac ^ 3 ≤ 7 ^ 3 := Nat.pow_le_pow_left (by omega) 3
            omega
          have hle3 : Ω (n - a) ≤ 3 := by
            by_contra h4'
            push Not at h4'
            have hpow := minFac_pow_le (m := n - a) (k := 4) (by omega) h4'
            have e4 : (n - a).minFac ^ 4 = (n - a).minFac * (n - a).minFac ^ 3 := by ring
            have e8 : 8 * (n - a).minFac ^ 3 ≤ (n - a).minFac * (n - a).minFac ^ 3 :=
              Nat.mul_le_mul_right _ hmf8
            omega
          obtain ⟨k, hk⟩ := hodd
          omega
        · exfalso
          have := minFac_of_inB (memI a h).2.2.2.2
          simp only [mem_insert, mem_singleton] at this
          rcases this with h' | h' | h' <;> rw [h'] at hmf <;> omega
    · rintro ⟨ha, h4, h2a, hap, hmf, h3⟩
      refine ⟨ha, h4, h2a, ?_, hmf, by rw [h3]; decide⟩
      refine mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨(memP a).mpr ⟨by omega, hap⟩, fun hD => ?_⟩))
      have hq := ((memD a).mp hD).2.2.2
      rw [ArithmeticFunction.cardFactors_apply_prime hq] at h3
      omega


end GoldbachObstruction.Wheel
