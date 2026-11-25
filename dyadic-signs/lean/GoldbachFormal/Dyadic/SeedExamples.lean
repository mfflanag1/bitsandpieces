import GoldbachFormal.Dyadic.TwoRow
import GoldbachFormal.Dyadic.Transport

/-!
# The two exact integer checks of SEED_THEOREM ("Exact integer checks and scope")

* `p = 13`: `D = 65`, `(b, d) = (3, 1)`, `k = 63`, `(V, U) = (4946935101, 304464797)`.
* `p = 11`: `D = 33`, `(b, d) = (49, 3)`, `k = 979`; `(V, U)` recomputed from
  `γ = a ^ 489 ε ^ (-148)`, `a = (7 + √33) / 2`, `ε = 23 + 4 √33` (`t = 244`, `j = -37`, `H = 4`).

Each instance is fed to the algebraic `two_row` lemma (hypotheses checked by kernel `decide`) and
then transported (`admissible_of_dvd`) to every `k` with `(k0 - 2) ∣ (k - 2)`.
-/

namespace DyadicSign

theorem seed13_k63 {h : ℕ → ℤ} (H : Admissible 63 h) : h 13 = h 5 :=
  two_row (k := 63) (p := 13) (s := 5) (b := 3) (d := 1) (U := 304464797) (V := 4946935101)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) H

/-- SEED_THEOREM route for `p = 13`: for every `k ≥ 3` with `61 ∣ k - 2`, `h 13 = h 5`. -/
theorem seed13_transport {k : ℕ} (hk : 3 ≤ k) (hdk : 61 ∣ k - 2) {h : ℕ → ℤ}
    (H : Admissible k h) : h 13 = h 5 :=
  seed13_k63 (admissible_of_dvd (by norm_num) hk hdk H)

theorem seed11_k979 {h : ℕ → ℤ} (H : Admissible 979 h) : h 11 = h 3 :=
  two_row (k := 979) (p := 11) (s := 3) (b := 49) (d := 3)
    (U := 49776899124412270131849837341142327599386071703039726860961265940312554260080632448629588286134062219798675471880542133969124506681022628889547589)
    (V := 3209434186031916223176527925149112082765248702694404980564557511356296212048134640872986017091127534134613902030261671012168204308482701239478948587)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) H

/-- SEED_THEOREM route for `p = 11`: for every `k ≥ 3` with `977 ∣ k - 2`, `h 11 = h 3`. -/
theorem seed11_transport {k : ℕ} (hk : 3 ≤ k) (hdk : 977 ∣ k - 2) {h : ℕ → ℤ}
    (H : Admissible k h) : h 11 = h 3 :=
  seed11_k979 (admissible_of_dvd (by norm_num) hk hdk H)

end DyadicSign
