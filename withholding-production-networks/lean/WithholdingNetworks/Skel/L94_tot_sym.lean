import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L92_sym_within

/-!
# Lemma L94: `tot_sym`

Group: wp. Difficulty guess: easy. Uses: `sym_within` (L92_sym_within).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- For a symmetric rule, `tot` is `c_j` times the payment of any reporting owner.

**Proof hint.** `sum_congr` with `sym_within`, then `sum_const`; the filter `{o : Fin n0 | o < c j}` has `c j` elements when `c j ≤ n0` (`Fin.card_filter_val_lt` or `card_map` of `Fin.castLE`). -/
theorem tot_sym {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (hy : IsSym y)
    (c : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (hc : c j ≤ n0) (o : Fin n0) (ho : o.val < c j) :
    tot y c j = c j * y (binP c) (j, o) := by
  have hsum : ∑ o' ∈ univ.filter (fun o' : Fin n0 => o'.val < c j), y (binP c) (j, o')
      = ∑ o' ∈ univ.filter (fun o' : Fin n0 => o'.val < c j), y (binP c) (j, o) :=
    Finset.sum_congr rfl (fun o' ho' =>
      (sym_within y hy c j o o' ho (Finset.mem_filter.mp ho').2).symm)
  have hcard : (univ.filter (fun o' : Fin n0 => o'.val < c j)).card = c j := by
    rw [Fin.card_filter_val_lt, min_eq_right hc]
  unfold tot
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]

end Withholding.Skel
