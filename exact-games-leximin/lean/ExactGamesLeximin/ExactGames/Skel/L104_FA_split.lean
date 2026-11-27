import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L100_FA_core
import ExactGamesLeximin.ExactGames.Skel.L101_FA_rows
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L104: `FA_split`

Group: famA. Uses: `FA_core` (L100_FA_core), `FA_rows` (L101_FA_rows), `envOf_bounds` (L04_envOf_bounds), `envOf_spec` (L01_envOf_spec), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.5 (l. 1155–1159, 1194): `(P ∪ Q, {f, g})` is a cut, `v({f, g}) = 0` (at `A₂`) `< 4 = φ(f) + φ(g)`, and `P ∪ {f}`, `Q ∪ {g}` are tight at `φ`.

**Proof hint.** Cut: `{f, g} = (cf (range (p+q)))ᶜ` (`ext`, `Fin.ext_iff`, `omega`); levels `1 < 2`. `v({f,g})`: `≥ 0` (nonneg rows), `≤ 0` at `.inl 2` (`FA_rows`). Tightness: `v (insert f (cf P)) = p + 2` (every row gives exactly `p + 2`, `FA_rows`, `envOf_spec`), and `ψ` gives `p + 2`. -/
theorem FA_split (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsCut (FA.psi p q) (cf (p + q + 2) (range (p + q))) {⟨p + q, by omega⟩, ⟨p + q + 1, by omega⟩} ∧
    FA.game p q {⟨p + q, by omega⟩, ⟨p + q + 1, by omega⟩} = 0 ∧
    xs (FA.psi p q) {⟨p + q, by omega⟩, ⟨p + q + 1, by omega⟩} = 4 ∧
    Tight (FA.game p q) (FA.psi p q) (insert ⟨p + q, by omega⟩ (cf (p + q + 2) (range p))) ∧
    Tight (FA.game p q) (FA.psi p q) (insert ⟨p + q + 1, by omega⟩ (cf (p + q + 2) (Ico p (p + q)))) := by
  obtain ⟨hR1, hR2, -, -, hR5⟩ := FA_rows p q hp hq
  set f : Fin (p + q + 2) := ⟨p + q, by omega⟩ with hfdef
  set g : Fin (p + q + 2) := ⟨p + q + 1, by omega⟩ with hgdef
  have hfg : f ≠ g := fun e => by have := congrArg Fin.val e; simp [hfdef, hgdef] at this
  have hpsi : FA.psi p q = FA.G p q (Sum.inl 0) := by funext i; rfl
  have hnn : ∀ j k, 0 ≤ FA.gen p q j k := by
    intro j k
    rcases j with a | j
    · fin_cases a
      · show 0 ≤ FA.A0 p q k
        unfold FA.A0; split_ifs <;> norm_num
      · show 0 ≤ FA.A1 p q k
        unfold FA.A1 FA.pi FA.sig; split_ifs <;> norm_num
      · show 0 ≤ FA.A2 p q k
        unfold FA.A2 FA.pi FA.sig'; split_ifs <;> norm_num
    · simp only [FA.gen]
      split_ifs
      · unfold FA.A3 FA.sig; split_ifs <;> norm_num
      · unfold FA.A4 FA.pi; split_ifs <;> norm_num
      · unfold FA.A0; split_ifs <;> norm_num
  have hcfm : ∀ i : Fin (p + q + 2), ∀ K : Finset ℕ, i ∈ cf (p + q + 2) K ↔ i.val ∈ K := by
    intro i K; simp [cf]
  have hτ : ∀ j, xs (FA.G p q j) univ = (p : ℝ) + q + 4 := by
    intro j
    show ∑ i : Fin (p + q + 2), FA.gen p q j i.val = _
    rw [Fin.sum_univ_eq_sum_range (fun k => FA.gen p q j k) (p + q + 2)]
    exact FA_total p q hp hq j
  have hFpair : ∀ j, xs (FA.G p q j) {f, g} = FA.gen p q j (p + q) + FA.gen p q j (p + q + 1) := by
    intro j
    show ∑ i ∈ ({f, g} : Finset (Fin (p + q + 2))), FA.gen p q j i.val = _
    rw [Finset.sum_pair hfg]
  have hI1 : ∀ j, xs (FA.G p q j) (insert f (cf (p + q + 2) (range p))) =
      ∑ k ∈ range p, FA.gen p q j k + FA.gen p q j (p + q) := by
    intro j
    have hnot : f ∉ cf (p + q + 2) (range p) := by
      rw [hcfm]; simp [hfdef]
    show ∑ i ∈ insert f (cf (p + q + 2) (range p)), FA.gen p q j i.val = _
    rw [Finset.sum_insert hnot,
      (cf_facts (n := p + q + 2) (range p) (fun k hk => by simp at hk; omega)).1 (FA.gen p q j)]
    show FA.gen p q j (p + q) + _ = _
    ring
  have hI2 : ∀ j, xs (FA.G p q j) (insert g (cf (p + q + 2) (Ico p (p + q)))) =
      ∑ k ∈ Ico p (p + q), FA.gen p q j k + FA.gen p q j (p + q + 1) := by
    intro j
    have hnot : g ∉ cf (p + q + 2) (Ico p (p + q)) := by
      rw [hcfm]; simp [hgdef]
    show ∑ i ∈ insert g (cf (p + q + 2) (Ico p (p + q))), FA.gen p q j i.val = _
    rw [Finset.sum_insert hnot,
      (cf_facts (n := p + q + 2) (Ico p (p + q)) (fun k hk => by simp at hk; omega)).1 (FA.gen p q j)]
    show FA.gen p q j (p + q + 1) + _ = _
    ring
  have hgameF : FA.game p q {f, g} = 0 := by
    apply le_antisymm
    · have h0 := (envOf_spec (FA.G p q) {f, g}).1 (Sum.inl 2)
      rw [hFpair] at h0
      have := hR5
      show envOf (FA.G p q) {f, g} ≤ 0
      linarith
    · obtain ⟨j, hj⟩ := (envOf_spec (FA.G p q) {f, g}).2
      show 0 ≤ envOf (FA.G p q) {f, g}
      rw [hj, hFpair]
      linarith [hnn j (p + q), hnn j (p + q + 1)]
  have hpsiF : xs (FA.psi p q) {f, g} = 4 := by
    rw [hpsi, hFpair]
    show FA.A0 p q (p + q) + FA.A0 p q (p + q + 1) = 4
    unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  refine ⟨?_, hgameF, hpsiF, ?_, ?_⟩
  · have hcompl : (cf (p + q + 2) (range (p + q)))ᶜ = {f, g} := by
      ext i
      simp only [Finset.mem_compl, hcfm, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, hfdef, hgdef]
      have := i.isLt
      omega
    refine ⟨⟨⟨0, by omega⟩, by rw [hcfm]; simp; omega⟩, ⟨f, by simp⟩, hcompl.symm, ?_⟩
    intro i hi j hj
    rw [hcfm] at hi
    have hj' : j = f ∨ j = g := by simpa using hj
    have hi' := Finset.mem_range.mp hi
    rw [hpsi]
    show FA.A0 p q i.val < FA.A0 p q j.val
    rcases hj' with rfl | rfl
    · simp only [hfdef]
      unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    · simp only [hgdef]
      unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  · unfold Tight
    have hl : xs (FA.psi p q) (insert f (cf (p + q + 2) (range p))) = (p : ℝ) + 2 := by
      rw [hpsi, hI1]; exact hR1 (Sum.inl 0)
    rw [hl]
    obtain ⟨j, hj⟩ := (envOf_spec (FA.G p q) (insert f (cf (p + q + 2) (range p)))).2
    show _ = envOf (FA.G p q) _
    rw [hj, hI1]; exact (hR1 j).symm
  · unfold Tight
    have hl : xs (FA.psi p q) (insert g (cf (p + q + 2) (Ico p (p + q)))) = (q : ℝ) + 2 := by
      rw [hpsi, hI2]; exact hR2 (Sum.inl 0)
    rw [hl]
    obtain ⟨j, hj⟩ := (envOf_spec (FA.G p q) (insert g (cf (p + q + 2) (Ico p (p + q))))).2
    show _ = envOf (FA.G p q) _
    rw [hj, hI2]; exact (hR2 j).symm

end ExactGames.Skel
