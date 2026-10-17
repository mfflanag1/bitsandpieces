import ResultsEfx.Goods48.Leaves0
import ResultsEfx.Goods48.Leaves1

set_option linter.unusedSimpArgs false

namespace ResultsEfx

theorem nodeGoods48_0 : chunkCount 4 7 (efxGoods VGoods48 4) [0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods48 4) 6 [0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods48_0_0, leafGoods48_0_1, leafGoods48_0_2, leafGoods48_0_3]) <;> omega

theorem nodeGoods48_1 : chunkCount 4 7 (efxGoods VGoods48 4) [1] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods48 4) 6 [1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods48_1_0, leafGoods48_1_1, leafGoods48_1_2, leafGoods48_1_3]) <;> omega

theorem nodeGoods48_2 : chunkCount 4 7 (efxGoods VGoods48 4) [2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods48 4) 6 [2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods48_2_0, leafGoods48_2_1, leafGoods48_2_2, leafGoods48_2_3]) <;> omega

theorem nodeGoods48_3 : chunkCount 4 7 (efxGoods VGoods48 4) [3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods48 4) 6 [3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods48_3_0, leafGoods48_3_1, leafGoods48_3_2, leafGoods48_3_3]) <;> omega

theorem nodeGoods48_root : chunkCount 4 8 (efxGoods VGoods48 4) [] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods48 4) 7 []).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods48_0, nodeGoods48_1, nodeGoods48_2, nodeGoods48_3]) <;> omega

/-- The `4 × 8` instance has exactly 4 EFX₀ allocations (out of 4^8). -/
theorem efx0_count_Goods48 : (Finset.univ.filter (IsEFX0 MGoods48)).card = 4 := by
  rw [card_filter_eq_countP _ (efxGoods VGoods48 4) (fun A => (efxGoods_iff MGoods48 VGoods48 rowsGoods48 A).symm),
    ← chunkCount_nil]
  exact nodeGoods48_root

theorem pos_Goods48 : ∀ i g, 0 < MGoods48 i g := by decide

end ResultsEfx
