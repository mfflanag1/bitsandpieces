import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L04_tri_ell_facts

/-!
# Pilot lemma L24: `tri_pstar_prot`

Group: triangle. Difficulty guess: hard. Uses: `tri_ell_facts` (L04_tri_ell_facts).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L24_tri_pstar_prot.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`: `p*` is `1/(2q+3)`-protected and positive.

**Proof hint.** Let `θ = 1/(2q+3)`, `α = θ/(q+1)`. Closed form `ell s = θ + s(α + 2θ)` (`Params.ell`,
`Finset.sum_const`). Then `ell q = 1 - α - θ` (check `θ(2q+3) = 1`), and for `s ≤ q`,
`θ ≤ ell s ≤ 1 - α - θ`. Coordinates: weak `a`: `α = θ·(1/(q+1))` (equality); `a_(O_k) = 4 - θ - ell k
≥ 3 - θ ≥ 4θ`; `b_(L_s) = 1 - α - ell s ≥ θ`; `b_(R_k) = 1 - α - θ ≥ θ`; `b_(O_k) = θ`;
`c_(L_s) = ell s ≥ θ`; `c_(R_k) = θ`; `c_(O_k) = ell k ≥ θ`. All `≥ θ·H > 0`. Case on the player
(`obtain ⟨a,t⟩; rcases t; fin_cases a`), `simp [pstar, alloc, pstarParams, Params.o, H, Protected]`,
then `field_simp`/`nlinarith` with `(s : ℚ) ≤ q`. -/
private lemma pstar_ell (q s : ℕ) :
    (pstarParams q).ell s = 1 / (2 * (q:ℚ) + 3) +
      (s:ℚ) * (1 / (2 * (q:ℚ) + 3) / ((q:ℚ) + 1) + 2 * (1 / (2 * (q:ℚ) + 3))) := by
  simp only [Params.ell, pstarParams, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem tri_pstar_prot (q : ℕ) :
    Protected (H q) (1 / (2 * (q : ℚ) + 3)) (pstar q) ∧ ∀ i, 0 < pstar q i := by
  have hq : (0:ℚ) ≤ q := by positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℚ, θ = 1 / (2 * (q:ℚ) + 3) := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℚ, α = θ / ((q:ℚ) + 1) := ⟨_, rfl⟩
  rw [← hθdef]
  have hθpos : 0 < θ := by rw [hθdef]; positivity
  have hθe : θ * (2 * (q:ℚ) + 3) = 1 := by rw [hθdef]; field_simp
  have hαθ : α * ((q:ℚ) + 1) = θ := by rw [hαdef]; field_simp
  have hinv : α = θ * ((q:ℚ) + 1)⁻¹ := by rw [hαdef]; ring
  have hα0 : 0 ≤ α := by rw [hαdef]; exact div_nonneg hθpos.le (by positivity)
  have hθ3 : θ ≤ 1 / 3 := by
    rw [hθdef]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hαle : α ≤ θ := by rw [hαdef]; exact div_le_self hθpos.le (by linarith)
  have hE0 : 0 ≤ α + 2 * θ := by linarith
  have hid : (q:ℚ) * (α + 2 * θ) + α + 2 * θ = 1 := by linear_combination hαθ + hθe
  have hpα : (pstarParams q).α = α := by rw [hαdef, hθdef]; rfl
  have hpl0 : (pstarParams q).l0 = θ := by rw [hθdef]; rfl
  have hpd : ∀ k, (pstarParams q).d k = θ := fun k => by rw [hθdef]; rfl
  have hpr : ∀ k, (pstarParams q).r k = θ := fun k => by rw [hθdef]; rfl
  have hpe : ∀ k, (pstarParams q).e k = 0 := fun k => rfl
  have hpf : ∀ k, (pstarParams q).f k = 0 := fun k => rfl
  have hpell : ∀ s : ℕ, (pstarParams q).ell s = θ + (s:ℚ) * (α + 2 * θ) := by
    intro s
    simp only [Params.ell, pstarParams, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hαdef, hθdef]
    ring
  have hH : ∀ i, 0 < H q i := by
    rintro ⟨a, t⟩
    rcases t with s | k | k <;> fin_cases a <;> simp [H] <;> positivity
  have hprot : Protected (H q) θ (pstar q) := by
    unfold Protected pstar
    rintro ⟨a, t⟩
    rcases t with s | k | k
    · have hs : (s:ℚ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.mp s.isLt
      have hs0 : (0:ℚ) ≤ (s:ℚ) := by positivity
      have hsE := mul_le_mul_of_nonneg_right hs hE0
      have hsE0 := mul_nonneg hs0 hE0
      fin_cases a <;> simp only [alloc, Params.o, hpell, hpα, hpl0, hpd, hpr, hpe, hpf] <;>
        simp [H] <;> nlinarith
    · have hk : ((k:ℕ):ℚ) ≤ q := by exact_mod_cast k.isLt.le
      have hk0 : (0:ℚ) ≤ ((k:ℕ):ℚ) := by positivity
      have hkE := mul_le_mul_of_nonneg_right hk hE0
      have hkE0 := mul_nonneg hk0 hE0
      fin_cases a <;> simp only [alloc, Params.o, hpell, hpα, hpl0, hpd, hpr, hpe, hpf] <;>
        simp [H] <;> nlinarith
    · have hk : ((k:ℕ):ℚ) ≤ q := by exact_mod_cast k.isLt.le
      have hk0 : (0:ℚ) ≤ ((k:ℕ):ℚ) := by positivity
      have hkE := mul_le_mul_of_nonneg_right hk hE0
      have hkE0 := mul_nonneg hk0 hE0
      fin_cases a <;> simp only [alloc, Params.o, hpell, hpα, hpl0, hpd, hpr, hpe, hpf] <;>
        simp [H] <;> nlinarith
  exact ⟨hprot, fun i => lt_of_lt_of_le (mul_pos hθpos (hH i)) (hprot i)⟩

end TriMarket.Pilot
