import ResultsEfx.Goods49.Leaves0
import ResultsEfx.Goods49.Leaves1
import ResultsEfx.Goods49.Leaves2
import ResultsEfx.Goods49.Leaves3

set_option linter.unusedSimpArgs false

namespace ResultsEfx

theorem nodeGoods49_0_0 : chunkCount 4 7 (efxGoods VGoods49 4) [0, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_0_0_0, leafGoods49_0_0_1, leafGoods49_0_0_2, leafGoods49_0_0_3]) <;> omega

theorem nodeGoods49_0_1 : chunkCount 4 7 (efxGoods VGoods49 4) [0, 1] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_0_1_0, leafGoods49_0_1_1, leafGoods49_0_1_2, leafGoods49_0_1_3]) <;> omega

theorem nodeGoods49_0_2 : chunkCount 4 7 (efxGoods VGoods49 4) [0, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_0_2_0, leafGoods49_0_2_1, leafGoods49_0_2_2, leafGoods49_0_2_3]) <;> omega

theorem nodeGoods49_0_3 : chunkCount 4 7 (efxGoods VGoods49 4) [0, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_0_3_0, leafGoods49_0_3_1, leafGoods49_0_3_2, leafGoods49_0_3_3]) <;> omega

theorem nodeGoods49_1_0 : chunkCount 4 7 (efxGoods VGoods49 4) [1, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_1_0_0, leafGoods49_1_0_1, leafGoods49_1_0_2, leafGoods49_1_0_3]) <;> omega

theorem nodeGoods49_1_1 : chunkCount 4 7 (efxGoods VGoods49 4) [1, 1] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_1_1_0, leafGoods49_1_1_1, leafGoods49_1_1_2, leafGoods49_1_1_3]) <;> omega

theorem nodeGoods49_1_2 : chunkCount 4 7 (efxGoods VGoods49 4) [1, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_1_2_0, leafGoods49_1_2_1, leafGoods49_1_2_2, leafGoods49_1_2_3]) <;> omega

theorem nodeGoods49_1_3 : chunkCount 4 7 (efxGoods VGoods49 4) [1, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_1_3_0, leafGoods49_1_3_1, leafGoods49_1_3_2, leafGoods49_1_3_3]) <;> omega

theorem nodeGoods49_2_0 : chunkCount 4 7 (efxGoods VGoods49 4) [2, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_2_0_0, leafGoods49_2_0_1, leafGoods49_2_0_2, leafGoods49_2_0_3]) <;> omega

theorem nodeGoods49_2_1 : chunkCount 4 7 (efxGoods VGoods49 4) [2, 1] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_2_1_0, leafGoods49_2_1_1, leafGoods49_2_1_2, leafGoods49_2_1_3]) <;> omega

theorem nodeGoods49_2_2 : chunkCount 4 7 (efxGoods VGoods49 4) [2, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_2_2_0, leafGoods49_2_2_1, leafGoods49_2_2_2, leafGoods49_2_2_3]) <;> omega

theorem nodeGoods49_2_3 : chunkCount 4 7 (efxGoods VGoods49 4) [2, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_2_3_0, leafGoods49_2_3_1, leafGoods49_2_3_2, leafGoods49_2_3_3]) <;> omega

theorem nodeGoods49_3_0 : chunkCount 4 7 (efxGoods VGoods49 4) [3, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_3_0_0, leafGoods49_3_0_1, leafGoods49_3_0_2, leafGoods49_3_0_3]) <;> omega

theorem nodeGoods49_3_1 : chunkCount 4 7 (efxGoods VGoods49 4) [3, 1] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_3_1_0, leafGoods49_3_1_1, leafGoods49_3_1_2, leafGoods49_3_1_3]) <;> omega

theorem nodeGoods49_3_2 : chunkCount 4 7 (efxGoods VGoods49 4) [3, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_3_2_0, leafGoods49_3_2_1, leafGoods49_3_2_2, leafGoods49_3_2_3]) <;> omega

theorem nodeGoods49_3_3 : chunkCount 4 7 (efxGoods VGoods49 4) [3, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 6 [3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods49_3_3_0, leafGoods49_3_3_1, leafGoods49_3_3_2, leafGoods49_3_3_3]) <;> omega

theorem nodeGoods49_0 : chunkCount 4 8 (efxGoods VGoods49 4) [0] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 7 [0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods49_0_0, nodeGoods49_0_1, nodeGoods49_0_2, nodeGoods49_0_3]) <;> omega

theorem nodeGoods49_1 : chunkCount 4 8 (efxGoods VGoods49 4) [1] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 7 [1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods49_1_0, nodeGoods49_1_1, nodeGoods49_1_2, nodeGoods49_1_3]) <;> omega

theorem nodeGoods49_2 : chunkCount 4 8 (efxGoods VGoods49 4) [2] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 7 [2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods49_2_0, nodeGoods49_2_1, nodeGoods49_2_2, nodeGoods49_2_3]) <;> omega

theorem nodeGoods49_3 : chunkCount 4 8 (efxGoods VGoods49 4) [3] = 1 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 7 [3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods49_3_0, nodeGoods49_3_1, nodeGoods49_3_2, nodeGoods49_3_3]) <;> omega

theorem nodeGoods49_root : chunkCount 4 9 (efxGoods VGoods49 4) [] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods49 4) 8 []).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods49_0, nodeGoods49_1, nodeGoods49_2, nodeGoods49_3]) <;> omega

/-- The `4 × 9` instance has exactly 4 EFX₀ allocations (out of 4^9). -/
theorem efx0_count_Goods49 : (Finset.univ.filter (IsEFX0 MGoods49)).card = 4 := by
  rw [card_filter_eq_countP _ (efxGoods VGoods49 4) (fun A => (efxGoods_iff MGoods49 VGoods49 rowsGoods49 A).symm),
    ← chunkCount_nil]
  exact nodeGoods49_root

theorem pos_Goods49 : ∀ i g, 0 < MGoods49 i g := by decide

end ResultsEfx
