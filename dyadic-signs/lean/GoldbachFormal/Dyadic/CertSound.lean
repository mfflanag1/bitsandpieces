import GoldbachFormal.Dyadic.Transport

/-!
# Soundness of the certificate checker

`Cert.sound`: if `c.ok = true` then every `h` admissible at `2 ^ c.k` satisfies
`h p = h 3 ^ bexp p` for every `p ∈ targets`.
-/

namespace DyadicSign

variable {h : ℕ → ℤ}

/-- A checked row gives the relation `h D = 1`. -/
theorem Row.sound {k : ℕ} {r : Row} (hk : 1 ≤ k) (hr : r.ok k = true) (H : Admissible k h) :
    Odd r.D ∧ h r.D = 1 := by
  simp only [Row.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨hx, hlt⟩, heq⟩ := hr
  have hxodd : Odd r.x := Nat.odd_iff.mpr hx
  have hy : Odd (2 ^ k - r.x) := by
    have : Even (2 ^ k) := (Nat.even_pow' (by omega)).mpr even_two
    exact Nat.Even.sub_odd hlt.le this hxodd
  have hprod : Odd (r.D * (r.V * r.V)) := heq ▸ hxodd.mul hy
  have hD : Odd r.D := (Nat.odd_mul.mp hprod).1
  have hV : Odd r.V := (Nat.odd_mul.mp (Nat.odd_mul.mp hprod).2).1
  refine ⟨hD, ?_⟩
  have hrefl := H.refl r.x hxodd hlt
  have h1 : h (r.x * (2 ^ k - r.x)) = 1 := by
    rw [H.mul _ _ hxodd hy, ← hrefl]; exact H.sq_eq_one hxodd
  rwa [heq, H.mul_sq hD hV] at h1

/-- Square-class product of two relations is a relation. -/
theorem sqxor_sound (H : OddSign h) {a b : ℕ} (ha : Odd a) (hb : Odd b) (ha1 : h a = 1)
    (hb1 : h b = 1) : Odd (sqxor a b) ∧ h (sqxor a b) = 1 := by
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha.pos
  have key : a * b = (Nat.gcd a b * Nat.gcd a b) * (a' * b') := by
    calc a * b = (Nat.gcd a b * a') * (Nat.gcd a b * b') := by rw [← ha', ← hb']
      _ = (Nat.gcd a b * Nat.gcd a b) * (a' * b') := by ring
  have hs : sqxor a b = a' * b' := by
    unfold sqxor; rw [key, Nat.mul_div_cancel_left _ (Nat.mul_pos hg0 hg0)]
  have hag : Odd (Nat.gcd a b * a') := ha' ▸ ha
  have hbg : Odd (Nat.gcd a b * b') := hb' ▸ hb
  have hg : Odd (Nat.gcd a b) := (Nat.odd_mul.mp hag).1
  have ha'o : Odd a' := (Nat.odd_mul.mp hag).2
  have hb'o : Odd b' := (Nat.odd_mul.mp hbg).2
  rw [hs]
  refine ⟨ha'o.mul hb'o, ?_⟩
  rw [ha', H.mul _ _ hg ha'o] at ha1
  rw [hb', H.mul _ _ hg hb'o] at hb1
  have e1 := H.eq_of_mul_eq_one ha'o ha1
  have e2 := H.eq_of_mul_eq_one hb'o hb1
  rw [H.mul _ _ ha'o hb'o, ← e1, ← e2]
  exact H.sq_eq_one hg

theorem evalCombo_sound (H : OddSign h) {F : List ℕ} (hF : ∀ x ∈ F, Odd x ∧ h x = 1)
    (idxs : List ℕ) : Odd (evalCombo F idxs) ∧ h (evalCombo F idxs) = 1 := by
  unfold evalCombo
  suffices ∀ acc, Odd acc ∧ h acc = 1 →
      Odd (idxs.foldl (fun acc i => sqxor acc (F.getD i 1)) acc) ∧
      h (idxs.foldl (fun acc i => sqxor acc (F.getD i 1)) acc) = 1 from
    this 1 ⟨odd_one, H.one⟩
  induction idxs with
  | nil => intro acc hacc; exact hacc
  | cons i is ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    have hi : Odd (F.getD i 1) ∧ h (F.getD i 1) = 1 := by
      rw [List.getD_eq_getElem?_getD]
      cases hc : F[i]? with
      | none => exact ⟨odd_one, H.one⟩
      | some x => exact hF x (List.mem_of_getElem? hc)
    exact sqxor_sound H hacc.1 hi.1 hacc.2 hi.2

theorem eq_pow_bexp_of (H : OddSign h) {p : ℕ} (hodd : Odd (p * 3 ^ bexp p))
    (h1 : h (p * 3 ^ bexp p) = 1) : h p = h 3 ^ bexp p := by
  unfold bexp at *
  split_ifs at * with hb
  · simp only [pow_one] at *
    have hp : Odd p := (Nat.odd_mul.mp hodd).1
    rw [H.mul _ _ hp (by decide)] at h1
    exact H.eq_of_mul_eq_one (by decide) h1
  · simpa using h1

/-- **Certificate soundness** (for an arbitrary target list). -/
theorem Cert.sound_for {ts : List ℕ} {c : Cert} (hc : c.okFor ts = true) (H : Admissible c.k h) :
    ∀ p ∈ ts, h p = h 3 ^ bexp p := by
  simp only [Cert.okFor, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨hk, hrows⟩, hcombos⟩, htargets⟩ := hc
  have hF : ∀ x ∈ c.facts, Odd x ∧ h x = 1 := by
    intro x hx
    simp only [Cert.facts, List.mem_cons, List.mem_map] at hx
    obtain ⟨h7, h5⟩ := uniform_core hk H
    rcases hx with rfl | rfl | ⟨r, hr, rfl⟩
    · exact ⟨by decide, h7⟩
    · refine ⟨by decide, ?_⟩
      rw [show (15 : ℕ) = 3 * 5 from rfl, H.mul 3 5 (by decide) (by decide), h5]
      exact H.sq_eq_one (by decide)
    · exact Row.sound (by omega) (hrows r hr) H
  intro p hp
  obtain ⟨pc, hpc, hpe⟩ := htargets p hp
  have hval := hcombos pc hpc
  obtain ⟨hodd, h1⟩ := evalCombo_sound H.toOddSign hF pc.2
  rw [hval, hpe] at hodd h1
  exact eq_pow_bexp_of H.toOddSign hodd h1

theorem Cert.k_ge_three_of_okFor {ts : List ℕ} {c : Cert} (hc : c.okFor ts = true) : 3 ≤ c.k := by
  simp only [Cert.okFor, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1

/-- **Certificate soundness** (targets `5 ≤ p ≤ 83`). -/
theorem Cert.sound {c : Cert} (hc : c.ok = true) (H : Admissible c.k h) :
    ∀ p ∈ targets, h p = h 3 ^ bexp p :=
  Cert.sound_for hc H

end DyadicSign
