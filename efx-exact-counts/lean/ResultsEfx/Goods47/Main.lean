import ResultsEfx.Goods47.Leaves0

set_option linter.unusedSimpArgs false

namespace ResultsEfx

theorem nodeGoods47_root : chunkCount 4 7 (efxGoods VGoods47 4) [] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods47 4) 6 []).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods47_0, leafGoods47_1, leafGoods47_2, leafGoods47_3]) <;> omega

/-- The `4 × 7` instance has exactly 4 EFX₀ allocations (out of 4^7). -/
theorem efx0_count_Goods47 : (Finset.univ.filter (IsEFX0 MGoods47)).card = 4 := by
  rw [card_filter_eq_countP _ (efxGoods VGoods47 4) (fun A => (efxGoods_iff MGoods47 VGoods47 rowsGoods47 A).symm),
    ← chunkCount_nil]
  exact nodeGoods47_root

theorem pos_Goods47 : ∀ i g, 0 < MGoods47 i g := by decide

end ResultsEfx
