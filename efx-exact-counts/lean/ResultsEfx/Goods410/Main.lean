import ResultsEfx.Goods410.Leaves0
import ResultsEfx.Goods410.Leaves1
import ResultsEfx.Goods410.Leaves2
import ResultsEfx.Goods410.Leaves3
import ResultsEfx.Goods410.Leaves4
import ResultsEfx.Goods410.Leaves5
import ResultsEfx.Goods410.Leaves6
import ResultsEfx.Goods410.Leaves7
import ResultsEfx.Goods410.Leaves8
import ResultsEfx.Goods410.Leaves9
import ResultsEfx.Goods410.Leaves10
import ResultsEfx.Goods410.Leaves11
import ResultsEfx.Goods410.Leaves12
import ResultsEfx.Goods410.Leaves13
import ResultsEfx.Goods410.Leaves14
import ResultsEfx.Goods410.Leaves15

set_option linter.unusedSimpArgs false

namespace ResultsEfx

theorem nodeGoods410_0_0_0 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 0, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_0_0_0, leafGoods410_0_0_0_1, leafGoods410_0_0_0_2, leafGoods410_0_0_0_3]) <;> omega

theorem nodeGoods410_0_0_1 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 0, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_0_1_0, leafGoods410_0_0_1_1, leafGoods410_0_0_1_2, leafGoods410_0_0_1_3]) <;> omega

theorem nodeGoods410_0_0_2 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 0, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_0_2_0, leafGoods410_0_0_2_1, leafGoods410_0_0_2_2, leafGoods410_0_0_2_3]) <;> omega

theorem nodeGoods410_0_0_3 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 0, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_0_3_0, leafGoods410_0_0_3_1, leafGoods410_0_0_3_2, leafGoods410_0_0_3_3]) <;> omega

theorem nodeGoods410_0_1_0 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 1, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_1_0_0, leafGoods410_0_1_0_1, leafGoods410_0_1_0_2, leafGoods410_0_1_0_3]) <;> omega

theorem nodeGoods410_0_1_1 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 1, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_1_1_0, leafGoods410_0_1_1_1, leafGoods410_0_1_1_2, leafGoods410_0_1_1_3]) <;> omega

theorem nodeGoods410_0_1_2 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 1, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_1_2_0, leafGoods410_0_1_2_1, leafGoods410_0_1_2_2, leafGoods410_0_1_2_3]) <;> omega

theorem nodeGoods410_0_1_3 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 1, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_1_3_0, leafGoods410_0_1_3_1, leafGoods410_0_1_3_2, leafGoods410_0_1_3_3]) <;> omega

theorem nodeGoods410_0_2_0 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 2, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_2_0_0, leafGoods410_0_2_0_1, leafGoods410_0_2_0_2, leafGoods410_0_2_0_3]) <;> omega

theorem nodeGoods410_0_2_1 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 2, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_2_1_0, leafGoods410_0_2_1_1, leafGoods410_0_2_1_2, leafGoods410_0_2_1_3]) <;> omega

theorem nodeGoods410_0_2_2 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 2, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_2_2_0, leafGoods410_0_2_2_1, leafGoods410_0_2_2_2, leafGoods410_0_2_2_3]) <;> omega

theorem nodeGoods410_0_2_3 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 2, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_2_3_0, leafGoods410_0_2_3_1, leafGoods410_0_2_3_2, leafGoods410_0_2_3_3]) <;> omega

theorem nodeGoods410_0_3_0 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 3, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_3_0_0, leafGoods410_0_3_0_1, leafGoods410_0_3_0_2, leafGoods410_0_3_0_3]) <;> omega

theorem nodeGoods410_0_3_1 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 3, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_3_1_0, leafGoods410_0_3_1_1, leafGoods410_0_3_1_2, leafGoods410_0_3_1_3]) <;> omega

theorem nodeGoods410_0_3_2 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 3, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_3_2_0, leafGoods410_0_3_2_1, leafGoods410_0_3_2_2, leafGoods410_0_3_2_3]) <;> omega

theorem nodeGoods410_0_3_3 : chunkCount 4 7 (efxGoods VGoods410 4) [0, 3, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [0, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_0_3_3_0, leafGoods410_0_3_3_1, leafGoods410_0_3_3_2, leafGoods410_0_3_3_3]) <;> omega

theorem nodeGoods410_1_0_0 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 0, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_0_0_0, leafGoods410_1_0_0_1, leafGoods410_1_0_0_2, leafGoods410_1_0_0_3]) <;> omega

theorem nodeGoods410_1_0_1 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 0, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_0_1_0, leafGoods410_1_0_1_1, leafGoods410_1_0_1_2, leafGoods410_1_0_1_3]) <;> omega

theorem nodeGoods410_1_0_2 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 0, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_0_2_0, leafGoods410_1_0_2_1, leafGoods410_1_0_2_2, leafGoods410_1_0_2_3]) <;> omega

theorem nodeGoods410_1_0_3 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 0, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_0_3_0, leafGoods410_1_0_3_1, leafGoods410_1_0_3_2, leafGoods410_1_0_3_3]) <;> omega

theorem nodeGoods410_1_1_0 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 1, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_1_0_0, leafGoods410_1_1_0_1, leafGoods410_1_1_0_2, leafGoods410_1_1_0_3]) <;> omega

theorem nodeGoods410_1_1_1 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 1, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_1_1_0, leafGoods410_1_1_1_1, leafGoods410_1_1_1_2, leafGoods410_1_1_1_3]) <;> omega

theorem nodeGoods410_1_1_2 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 1, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_1_2_0, leafGoods410_1_1_2_1, leafGoods410_1_1_2_2, leafGoods410_1_1_2_3]) <;> omega

theorem nodeGoods410_1_1_3 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 1, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_1_3_0, leafGoods410_1_1_3_1, leafGoods410_1_1_3_2, leafGoods410_1_1_3_3]) <;> omega

theorem nodeGoods410_1_2_0 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 2, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_2_0_0, leafGoods410_1_2_0_1, leafGoods410_1_2_0_2, leafGoods410_1_2_0_3]) <;> omega

theorem nodeGoods410_1_2_1 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 2, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_2_1_0, leafGoods410_1_2_1_1, leafGoods410_1_2_1_2, leafGoods410_1_2_1_3]) <;> omega

theorem nodeGoods410_1_2_2 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 2, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_2_2_0, leafGoods410_1_2_2_1, leafGoods410_1_2_2_2, leafGoods410_1_2_2_3]) <;> omega

theorem nodeGoods410_1_2_3 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 2, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_2_3_0, leafGoods410_1_2_3_1, leafGoods410_1_2_3_2, leafGoods410_1_2_3_3]) <;> omega

theorem nodeGoods410_1_3_0 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 3, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_3_0_0, leafGoods410_1_3_0_1, leafGoods410_1_3_0_2, leafGoods410_1_3_0_3]) <;> omega

theorem nodeGoods410_1_3_1 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 3, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_3_1_0, leafGoods410_1_3_1_1, leafGoods410_1_3_1_2, leafGoods410_1_3_1_3]) <;> omega

theorem nodeGoods410_1_3_2 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 3, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_3_2_0, leafGoods410_1_3_2_1, leafGoods410_1_3_2_2, leafGoods410_1_3_2_3]) <;> omega

theorem nodeGoods410_1_3_3 : chunkCount 4 7 (efxGoods VGoods410 4) [1, 3, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [1, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_1_3_3_0, leafGoods410_1_3_3_1, leafGoods410_1_3_3_2, leafGoods410_1_3_3_3]) <;> omega

theorem nodeGoods410_2_0_0 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 0, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_0_0_0, leafGoods410_2_0_0_1, leafGoods410_2_0_0_2, leafGoods410_2_0_0_3]) <;> omega

theorem nodeGoods410_2_0_1 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 0, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_0_1_0, leafGoods410_2_0_1_1, leafGoods410_2_0_1_2, leafGoods410_2_0_1_3]) <;> omega

theorem nodeGoods410_2_0_2 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 0, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_0_2_0, leafGoods410_2_0_2_1, leafGoods410_2_0_2_2, leafGoods410_2_0_2_3]) <;> omega

theorem nodeGoods410_2_0_3 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 0, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_0_3_0, leafGoods410_2_0_3_1, leafGoods410_2_0_3_2, leafGoods410_2_0_3_3]) <;> omega

theorem nodeGoods410_2_1_0 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 1, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_1_0_0, leafGoods410_2_1_0_1, leafGoods410_2_1_0_2, leafGoods410_2_1_0_3]) <;> omega

theorem nodeGoods410_2_1_1 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 1, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_1_1_0, leafGoods410_2_1_1_1, leafGoods410_2_1_1_2, leafGoods410_2_1_1_3]) <;> omega

theorem nodeGoods410_2_1_2 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 1, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_1_2_0, leafGoods410_2_1_2_1, leafGoods410_2_1_2_2, leafGoods410_2_1_2_3]) <;> omega

theorem nodeGoods410_2_1_3 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 1, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_1_3_0, leafGoods410_2_1_3_1, leafGoods410_2_1_3_2, leafGoods410_2_1_3_3]) <;> omega

theorem nodeGoods410_2_2_0 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 2, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_2_0_0, leafGoods410_2_2_0_1, leafGoods410_2_2_0_2, leafGoods410_2_2_0_3]) <;> omega

theorem nodeGoods410_2_2_1 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 2, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_2_1_0, leafGoods410_2_2_1_1, leafGoods410_2_2_1_2, leafGoods410_2_2_1_3]) <;> omega

theorem nodeGoods410_2_2_2 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 2, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_2_2_0, leafGoods410_2_2_2_1, leafGoods410_2_2_2_2, leafGoods410_2_2_2_3]) <;> omega

theorem nodeGoods410_2_2_3 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 2, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_2_3_0, leafGoods410_2_2_3_1, leafGoods410_2_2_3_2, leafGoods410_2_2_3_3]) <;> omega

theorem nodeGoods410_2_3_0 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 3, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_3_0_0, leafGoods410_2_3_0_1, leafGoods410_2_3_0_2, leafGoods410_2_3_0_3]) <;> omega

theorem nodeGoods410_2_3_1 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 3, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_3_1_0, leafGoods410_2_3_1_1, leafGoods410_2_3_1_2, leafGoods410_2_3_1_3]) <;> omega

theorem nodeGoods410_2_3_2 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 3, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_3_2_0, leafGoods410_2_3_2_1, leafGoods410_2_3_2_2, leafGoods410_2_3_2_3]) <;> omega

theorem nodeGoods410_2_3_3 : chunkCount 4 7 (efxGoods VGoods410 4) [2, 3, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [2, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_2_3_3_0, leafGoods410_2_3_3_1, leafGoods410_2_3_3_2, leafGoods410_2_3_3_3]) <;> omega

theorem nodeGoods410_3_0_0 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 0, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_0_0_0, leafGoods410_3_0_0_1, leafGoods410_3_0_0_2, leafGoods410_3_0_0_3]) <;> omega

theorem nodeGoods410_3_0_1 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 0, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_0_1_0, leafGoods410_3_0_1_1, leafGoods410_3_0_1_2, leafGoods410_3_0_1_3]) <;> omega

theorem nodeGoods410_3_0_2 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 0, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_0_2_0, leafGoods410_3_0_2_1, leafGoods410_3_0_2_2, leafGoods410_3_0_2_3]) <;> omega

theorem nodeGoods410_3_0_3 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 0, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_0_3_0, leafGoods410_3_0_3_1, leafGoods410_3_0_3_2, leafGoods410_3_0_3_3]) <;> omega

theorem nodeGoods410_3_1_0 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 1, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_1_0_0, leafGoods410_3_1_0_1, leafGoods410_3_1_0_2, leafGoods410_3_1_0_3]) <;> omega

theorem nodeGoods410_3_1_1 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 1, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_1_1_0, leafGoods410_3_1_1_1, leafGoods410_3_1_1_2, leafGoods410_3_1_1_3]) <;> omega

theorem nodeGoods410_3_1_2 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 1, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_1_2_0, leafGoods410_3_1_2_1, leafGoods410_3_1_2_2, leafGoods410_3_1_2_3]) <;> omega

theorem nodeGoods410_3_1_3 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 1, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_1_3_0, leafGoods410_3_1_3_1, leafGoods410_3_1_3_2, leafGoods410_3_1_3_3]) <;> omega

theorem nodeGoods410_3_2_0 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 2, 0] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_2_0_0, leafGoods410_3_2_0_1, leafGoods410_3_2_0_2, leafGoods410_3_2_0_3]) <;> omega

theorem nodeGoods410_3_2_1 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 2, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_2_1_0, leafGoods410_3_2_1_1, leafGoods410_3_2_1_2, leafGoods410_3_2_1_3]) <;> omega

theorem nodeGoods410_3_2_2 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 2, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_2_2_0, leafGoods410_3_2_2_1, leafGoods410_3_2_2_2, leafGoods410_3_2_2_3]) <;> omega

theorem nodeGoods410_3_2_3 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 2, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_2_3_0, leafGoods410_3_2_3_1, leafGoods410_3_2_3_2, leafGoods410_3_2_3_3]) <;> omega

theorem nodeGoods410_3_3_0 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 3, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_3_0_0, leafGoods410_3_3_0_1, leafGoods410_3_3_0_2, leafGoods410_3_3_0_3]) <;> omega

theorem nodeGoods410_3_3_1 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 3, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_3_1_0, leafGoods410_3_3_1_1, leafGoods410_3_3_1_2, leafGoods410_3_3_1_3]) <;> omega

theorem nodeGoods410_3_3_2 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 3, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_3_2_0, leafGoods410_3_3_2_1, leafGoods410_3_3_2_2, leafGoods410_3_3_2_3]) <;> omega

theorem nodeGoods410_3_3_3 : chunkCount 4 7 (efxGoods VGoods410 4) [3, 3, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 6 [3, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafGoods410_3_3_3_0, leafGoods410_3_3_3_1, leafGoods410_3_3_3_2, leafGoods410_3_3_3_3]) <;> omega

theorem nodeGoods410_0_0 : chunkCount 4 8 (efxGoods VGoods410 4) [0, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_0_0_0, nodeGoods410_0_0_1, nodeGoods410_0_0_2, nodeGoods410_0_0_3]) <;> omega

theorem nodeGoods410_0_1 : chunkCount 4 8 (efxGoods VGoods410 4) [0, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_0_1_0, nodeGoods410_0_1_1, nodeGoods410_0_1_2, nodeGoods410_0_1_3]) <;> omega

theorem nodeGoods410_0_2 : chunkCount 4 8 (efxGoods VGoods410 4) [0, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_0_2_0, nodeGoods410_0_2_1, nodeGoods410_0_2_2, nodeGoods410_0_2_3]) <;> omega

theorem nodeGoods410_0_3 : chunkCount 4 8 (efxGoods VGoods410 4) [0, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_0_3_0, nodeGoods410_0_3_1, nodeGoods410_0_3_2, nodeGoods410_0_3_3]) <;> omega

theorem nodeGoods410_1_0 : chunkCount 4 8 (efxGoods VGoods410 4) [1, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_1_0_0, nodeGoods410_1_0_1, nodeGoods410_1_0_2, nodeGoods410_1_0_3]) <;> omega

theorem nodeGoods410_1_1 : chunkCount 4 8 (efxGoods VGoods410 4) [1, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_1_1_0, nodeGoods410_1_1_1, nodeGoods410_1_1_2, nodeGoods410_1_1_3]) <;> omega

theorem nodeGoods410_1_2 : chunkCount 4 8 (efxGoods VGoods410 4) [1, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_1_2_0, nodeGoods410_1_2_1, nodeGoods410_1_2_2, nodeGoods410_1_2_3]) <;> omega

theorem nodeGoods410_1_3 : chunkCount 4 8 (efxGoods VGoods410 4) [1, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_1_3_0, nodeGoods410_1_3_1, nodeGoods410_1_3_2, nodeGoods410_1_3_3]) <;> omega

theorem nodeGoods410_2_0 : chunkCount 4 8 (efxGoods VGoods410 4) [2, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_2_0_0, nodeGoods410_2_0_1, nodeGoods410_2_0_2, nodeGoods410_2_0_3]) <;> omega

theorem nodeGoods410_2_1 : chunkCount 4 8 (efxGoods VGoods410 4) [2, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_2_1_0, nodeGoods410_2_1_1, nodeGoods410_2_1_2, nodeGoods410_2_1_3]) <;> omega

theorem nodeGoods410_2_2 : chunkCount 4 8 (efxGoods VGoods410 4) [2, 2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_2_2_0, nodeGoods410_2_2_1, nodeGoods410_2_2_2, nodeGoods410_2_2_3]) <;> omega

theorem nodeGoods410_2_3 : chunkCount 4 8 (efxGoods VGoods410 4) [2, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_2_3_0, nodeGoods410_2_3_1, nodeGoods410_2_3_2, nodeGoods410_2_3_3]) <;> omega

theorem nodeGoods410_3_0 : chunkCount 4 8 (efxGoods VGoods410 4) [3, 0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_3_0_0, nodeGoods410_3_0_1, nodeGoods410_3_0_2, nodeGoods410_3_0_3]) <;> omega

theorem nodeGoods410_3_1 : chunkCount 4 8 (efxGoods VGoods410 4) [3, 1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_3_1_0, nodeGoods410_3_1_1, nodeGoods410_3_1_2, nodeGoods410_3_1_3]) <;> omega

theorem nodeGoods410_3_2 : chunkCount 4 8 (efxGoods VGoods410 4) [3, 2] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_3_2_0, nodeGoods410_3_2_1, nodeGoods410_3_2_2, nodeGoods410_3_2_3]) <;> omega

theorem nodeGoods410_3_3 : chunkCount 4 8 (efxGoods VGoods410 4) [3, 3] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 7 [3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_3_3_0, nodeGoods410_3_3_1, nodeGoods410_3_3_2, nodeGoods410_3_3_3]) <;> omega

theorem nodeGoods410_0 : chunkCount 4 9 (efxGoods VGoods410 4) [0] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 8 [0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_0_0, nodeGoods410_0_1, nodeGoods410_0_2, nodeGoods410_0_3]) <;> omega

theorem nodeGoods410_1 : chunkCount 4 9 (efxGoods VGoods410 4) [1] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 8 [1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_1_0, nodeGoods410_1_1, nodeGoods410_1_2, nodeGoods410_1_3]) <;> omega

theorem nodeGoods410_2 : chunkCount 4 9 (efxGoods VGoods410 4) [2] = 0 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 8 [2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_2_0, nodeGoods410_2_1, nodeGoods410_2_2, nodeGoods410_2_3]) <;> omega

theorem nodeGoods410_3 : chunkCount 4 9 (efxGoods VGoods410 4) [3] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 8 [3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_3_0, nodeGoods410_3_1, nodeGoods410_3_2, nodeGoods410_3_3]) <;> omega

theorem nodeGoods410_root : chunkCount 4 10 (efxGoods VGoods410 4) [] = 4 := by
  refine (chunkCount_succ (efxGoods VGoods410 4) 9 []).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeGoods410_0, nodeGoods410_1, nodeGoods410_2, nodeGoods410_3]) <;> omega

/-- The `4 × 10` instance has exactly 4 EFX₀ allocations (out of 4^10). -/
theorem efx0_count_Goods410 : (Finset.univ.filter (IsEFX0 MGoods410)).card = 4 := by
  rw [card_filter_eq_countP _ (efxGoods VGoods410 4) (fun A => (efxGoods_iff MGoods410 VGoods410 rowsGoods410 A).symm),
    ← chunkCount_nil]
  exact nodeGoods410_root

theorem pos_Goods410 : ∀ i g, 0 < MGoods410 i g := by decide

end ResultsEfx
