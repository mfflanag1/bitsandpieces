import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L107_FB_core
import ExactGamesLeximin.ExactGames.Skel.L108_FB_rows
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L111: `FB_split`

Group: famB. Uses: `FB_core` (L107_FB_core), `FB_rows` (L108_FB_rows), `envOf_bounds` (L04_envOf_bounds), `envOf_spec` (L01_envOf_spec), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.6 (l. 1201–1205, 1231–1232): `({a} ∪ Q, {f, g})` is a cut, `v({f, g}) = q < 2q - 2 = φ(f) + φ(g)`, and `{a, f}`, `Q ∪ {g}` are tight at `φ`.

**Proof hint.** Cut: `{f, g} = (cf (range (q+1)))ᶜ`, levels `1 < q - 1` (`q ≥ 3`). `v({f,g}) = q`: `≥` by `envOf_bounds` and `FB_rows`, `≤` at row `1`. Tightness: every row gives exactly `q` on `{a, f}` and `2q - 1` on `Q ∪ {g}` (`FB_rows`, `envOf_spec`), as does `ψ`. -/
theorem FB_split (q : ℕ) (hq : 3 ≤ q) :
    IsCut (FB.psi q) (cf (q + 3) (range (q + 1))) {⟨q + 1, by omega⟩, ⟨q + 2, by omega⟩} ∧
    FB.game q {⟨q + 1, by omega⟩, ⟨q + 2, by omega⟩} = q ∧
    xs (FB.psi q) {⟨q + 1, by omega⟩, ⟨q + 2, by omega⟩} = 2 * (q : ℝ) - 2 ∧
    Tight (FB.game q) (FB.psi q) (insert ⟨q + 1, by omega⟩ (cf (q + 3) {0})) ∧
    Tight (FB.game q) (FB.psi q) (insert ⟨q + 2, by omega⟩ (cf (q + 3) (Icc 1 q))) := by
  obtain ⟨hR1, hR2, -, -, hR5, hR6⟩ := FB_rows q hq
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  set f : Fin (q + 3) := ⟨q + 1, by omega⟩ with hfdef
  set g : Fin (q + 3) := ⟨q + 2, by omega⟩ with hgdef
  have hfg : f ≠ g := fun e => by have := congrArg Fin.val e; simp [hfdef, hgdef] at this
  have hpsi : FB.psi q = FB.G q 0 := by funext i; rfl
  have hcfm : ∀ i : Fin (q + 3), ∀ K : Finset ℕ, i ∈ cf (q + 3) K ↔ i.val ∈ K := by
    intro i K; simp [cf]
  have hFpair : ∀ j, xs (FB.G q j) {f, g} = FB.gen q j (q + 1) + FB.gen q j (q + 2) := by
    intro j
    show ∑ i ∈ ({f, g} : Finset (Fin (q + 3))), FB.gen q j i.val = _
    rw [Finset.sum_pair hfg]
  have hI1 : ∀ j, xs (FB.G q j) (insert f (cf (q + 3) {0})) = FB.gen q j 0 + FB.gen q j (q + 1) := by
    intro j
    have hnot : f ∉ cf (q + 3) {0} := by
      rw [hcfm]; simp [hfdef]
    show ∑ i ∈ insert f (cf (q + 3) {0}), FB.gen q j i.val = _
    rw [Finset.sum_insert hnot,
      (cf_facts (n := q + 3) {0} (fun k hk => by simp at hk; omega)).1 (FB.gen q j),
      Finset.sum_singleton]
    show FB.gen q j (q + 1) + _ = _
    ring
  have hI2 : ∀ j, xs (FB.G q j) (insert g (cf (q + 3) (Icc 1 q))) =
      ∑ k ∈ Icc 1 q, FB.gen q j k + FB.gen q j (q + 2) := by
    intro j
    have hnot : g ∉ cf (q + 3) (Icc 1 q) := by
      rw [hcfm]; simp [hgdef]
    show ∑ i ∈ insert g (cf (q + 3) (Icc 1 q)), FB.gen q j i.val = _
    rw [Finset.sum_insert hnot,
      (cf_facts (n := q + 3) (Icc 1 q) (fun k hk => by simp at hk; omega)).1 (FB.gen q j)]
    show FB.gen q j (q + 2) + _ = _
    ring
  have hgameF : FB.game q {f, g} = q := by
    apply le_antisymm
    · have h0 := (envOf_spec (FB.G q) {f, g}).1 1
      rw [hFpair] at h0
      show envOf (FB.G q) {f, g} ≤ q
      linarith
    · obtain ⟨j, hj⟩ := (envOf_spec (FB.G q) {f, g}).2
      show (q : ℝ) ≤ envOf (FB.G q) {f, g}
      rw [hj, hFpair]
      exact hR5 j
  have hpsiF : xs (FB.psi q) {f, g} = 2 * (q : ℝ) - 2 := by
    rw [hpsi, hFpair]
    show FB.B0 q (q + 1) + FB.B0 q (q + 2) = _
    unfold FB.B0; split_ifs <;> first | (exfalso; omega) | (push_cast; linarith) | (exfalso; simp_all; done)
  refine ⟨?_, hgameF, hpsiF, ?_, ?_⟩
  · have hcompl : (cf (q + 3) (range (q + 1)))ᶜ = {f, g} := by
      ext i
      simp only [Finset.mem_compl, hcfm, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, hfdef, hgdef]
      have := i.isLt
      omega
    refine ⟨⟨⟨0, by omega⟩, by rw [hcfm]; simp⟩, ⟨f, by simp⟩, hcompl.symm, ?_⟩
    intro i hi j hj
    rw [hcfm] at hi
    have hj' : j = f ∨ j = g := by simpa using hj
    have hi' := Finset.mem_range.mp hi
    rw [hpsi]
    show FB.B0 q i.val < FB.B0 q j.val
    rcases hj' with rfl | rfl
    · simp only [hfdef]
      unfold FB.B0; split_ifs <;> first | (exfalso; omega) | (push_cast; linarith) | (exfalso; simp_all; done)
    · simp only [hgdef]
      unfold FB.B0; split_ifs <;> first | (exfalso; omega) | (push_cast; linarith) | (exfalso; simp_all; done)
  · unfold Tight
    have hl : xs (FB.psi q) (insert f (cf (q + 3) {0})) = q := by
      rw [hpsi, hI1]; exact hR1 0
    rw [hl]
    obtain ⟨j, hj⟩ := (envOf_spec (FB.G q) (insert f (cf (q + 3) {0}))).2
    show _ = envOf (FB.G q) _
    rw [hj, hI1]; exact (hR1 j).symm
  · unfold Tight
    have hl : xs (FB.psi q) (insert g (cf (q + 3) (Icc 1 q))) = 2 * (q : ℝ) - 1 := by
      rw [hpsi, hI2]; exact hR2 0
    rw [hl]
    obtain ⟨j, hj⟩ := (envOf_spec (FB.G q) (insert g (cf (q + 3) (Icc 1 q)))).2
    show _ = envOf (FB.G q) _
    rw [hj, hI2]; exact (hR2 j).symm

end ExactGames.Skel
