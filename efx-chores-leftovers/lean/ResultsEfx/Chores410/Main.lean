import ResultsEfx.Chores410.Leaves0
import ResultsEfx.Chores410.Leaves1
import ResultsEfx.Chores410.Leaves2
import ResultsEfx.Chores410.Leaves3
import ResultsEfx.Chores410.Leaves4
import ResultsEfx.Chores410.Leaves5
import ResultsEfx.Chores410.Leaves6
import ResultsEfx.Chores410.Leaves7
import ResultsEfx.Chores410.Leaves8
import ResultsEfx.Chores410.Leaves9
import ResultsEfx.Chores410.Leaves10
import ResultsEfx.Chores410.Leaves11
import ResultsEfx.Chores410.Leaves12
import ResultsEfx.Chores410.Leaves13
import ResultsEfx.Chores410.Leaves14
import ResultsEfx.Chores410.Leaves15

set_option linter.unusedSimpArgs false

namespace ResultsEfx

theorem nodeChores410_0_0_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 0, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_0_0_0, leafChores410_0_0_0_1, leafChores410_0_0_0_2, leafChores410_0_0_0_3]) <;> omega

theorem nodeChores410_0_0_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 0, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_0_1_0, leafChores410_0_0_1_1, leafChores410_0_0_1_2, leafChores410_0_0_1_3]) <;> omega

theorem nodeChores410_0_0_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 0, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_0_2_0, leafChores410_0_0_2_1, leafChores410_0_0_2_2, leafChores410_0_0_2_3]) <;> omega

theorem nodeChores410_0_0_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 0, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_0_3_0, leafChores410_0_0_3_1, leafChores410_0_0_3_2, leafChores410_0_0_3_3]) <;> omega

theorem nodeChores410_0_1_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 1, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_1_0_0, leafChores410_0_1_0_1, leafChores410_0_1_0_2, leafChores410_0_1_0_3]) <;> omega

theorem nodeChores410_0_1_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 1, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_1_1_0, leafChores410_0_1_1_1, leafChores410_0_1_1_2, leafChores410_0_1_1_3]) <;> omega

theorem nodeChores410_0_1_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 1, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_1_2_0, leafChores410_0_1_2_1, leafChores410_0_1_2_2, leafChores410_0_1_2_3]) <;> omega

theorem nodeChores410_0_1_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 1, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_1_3_0, leafChores410_0_1_3_1, leafChores410_0_1_3_2, leafChores410_0_1_3_3]) <;> omega

theorem nodeChores410_0_2_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 2, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_2_0_0, leafChores410_0_2_0_1, leafChores410_0_2_0_2, leafChores410_0_2_0_3]) <;> omega

theorem nodeChores410_0_2_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 2, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_2_1_0, leafChores410_0_2_1_1, leafChores410_0_2_1_2, leafChores410_0_2_1_3]) <;> omega

theorem nodeChores410_0_2_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 2, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_2_2_0, leafChores410_0_2_2_1, leafChores410_0_2_2_2, leafChores410_0_2_2_3]) <;> omega

theorem nodeChores410_0_2_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 2, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_2_3_0, leafChores410_0_2_3_1, leafChores410_0_2_3_2, leafChores410_0_2_3_3]) <;> omega

theorem nodeChores410_0_3_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 3, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_3_0_0, leafChores410_0_3_0_1, leafChores410_0_3_0_2, leafChores410_0_3_0_3]) <;> omega

theorem nodeChores410_0_3_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 3, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_3_1_0, leafChores410_0_3_1_1, leafChores410_0_3_1_2, leafChores410_0_3_1_3]) <;> omega

theorem nodeChores410_0_3_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 3, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_3_2_0, leafChores410_0_3_2_1, leafChores410_0_3_2_2, leafChores410_0_3_2_3]) <;> omega

theorem nodeChores410_0_3_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [0, 3, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [0, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_0_3_3_0, leafChores410_0_3_3_1, leafChores410_0_3_3_2, leafChores410_0_3_3_3]) <;> omega

theorem nodeChores410_1_0_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 0, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_0_0_0, leafChores410_1_0_0_1, leafChores410_1_0_0_2, leafChores410_1_0_0_3]) <;> omega

theorem nodeChores410_1_0_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 0, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_0_1_0, leafChores410_1_0_1_1, leafChores410_1_0_1_2, leafChores410_1_0_1_3]) <;> omega

theorem nodeChores410_1_0_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 0, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_0_2_0, leafChores410_1_0_2_1, leafChores410_1_0_2_2, leafChores410_1_0_2_3]) <;> omega

theorem nodeChores410_1_0_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 0, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_0_3_0, leafChores410_1_0_3_1, leafChores410_1_0_3_2, leafChores410_1_0_3_3]) <;> omega

theorem nodeChores410_1_1_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 1, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_1_0_0, leafChores410_1_1_0_1, leafChores410_1_1_0_2, leafChores410_1_1_0_3]) <;> omega

theorem nodeChores410_1_1_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 1, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_1_1_0, leafChores410_1_1_1_1, leafChores410_1_1_1_2, leafChores410_1_1_1_3]) <;> omega

theorem nodeChores410_1_1_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 1, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_1_2_0, leafChores410_1_1_2_1, leafChores410_1_1_2_2, leafChores410_1_1_2_3]) <;> omega

theorem nodeChores410_1_1_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 1, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_1_3_0, leafChores410_1_1_3_1, leafChores410_1_1_3_2, leafChores410_1_1_3_3]) <;> omega

theorem nodeChores410_1_2_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 2, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_2_0_0, leafChores410_1_2_0_1, leafChores410_1_2_0_2, leafChores410_1_2_0_3]) <;> omega

theorem nodeChores410_1_2_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 2, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_2_1_0, leafChores410_1_2_1_1, leafChores410_1_2_1_2, leafChores410_1_2_1_3]) <;> omega

theorem nodeChores410_1_2_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 2, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_2_2_0, leafChores410_1_2_2_1, leafChores410_1_2_2_2, leafChores410_1_2_2_3]) <;> omega

theorem nodeChores410_1_2_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 2, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_2_3_0, leafChores410_1_2_3_1, leafChores410_1_2_3_2, leafChores410_1_2_3_3]) <;> omega

theorem nodeChores410_1_3_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 3, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_3_0_0, leafChores410_1_3_0_1, leafChores410_1_3_0_2, leafChores410_1_3_0_3]) <;> omega

theorem nodeChores410_1_3_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 3, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_3_1_0, leafChores410_1_3_1_1, leafChores410_1_3_1_2, leafChores410_1_3_1_3]) <;> omega

theorem nodeChores410_1_3_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 3, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_3_2_0, leafChores410_1_3_2_1, leafChores410_1_3_2_2, leafChores410_1_3_2_3]) <;> omega

theorem nodeChores410_1_3_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [1, 3, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [1, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_1_3_3_0, leafChores410_1_3_3_1, leafChores410_1_3_3_2, leafChores410_1_3_3_3]) <;> omega

theorem nodeChores410_2_0_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 0, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_0_0_0, leafChores410_2_0_0_1, leafChores410_2_0_0_2, leafChores410_2_0_0_3]) <;> omega

theorem nodeChores410_2_0_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 0, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_0_1_0, leafChores410_2_0_1_1, leafChores410_2_0_1_2, leafChores410_2_0_1_3]) <;> omega

theorem nodeChores410_2_0_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 0, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_0_2_0, leafChores410_2_0_2_1, leafChores410_2_0_2_2, leafChores410_2_0_2_3]) <;> omega

theorem nodeChores410_2_0_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 0, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_0_3_0, leafChores410_2_0_3_1, leafChores410_2_0_3_2, leafChores410_2_0_3_3]) <;> omega

theorem nodeChores410_2_1_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 1, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_1_0_0, leafChores410_2_1_0_1, leafChores410_2_1_0_2, leafChores410_2_1_0_3]) <;> omega

theorem nodeChores410_2_1_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 1, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_1_1_0, leafChores410_2_1_1_1, leafChores410_2_1_1_2, leafChores410_2_1_1_3]) <;> omega

theorem nodeChores410_2_1_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 1, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_1_2_0, leafChores410_2_1_2_1, leafChores410_2_1_2_2, leafChores410_2_1_2_3]) <;> omega

theorem nodeChores410_2_1_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 1, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_1_3_0, leafChores410_2_1_3_1, leafChores410_2_1_3_2, leafChores410_2_1_3_3]) <;> omega

theorem nodeChores410_2_2_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 2, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_2_0_0, leafChores410_2_2_0_1, leafChores410_2_2_0_2, leafChores410_2_2_0_3]) <;> omega

theorem nodeChores410_2_2_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 2, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_2_1_0, leafChores410_2_2_1_1, leafChores410_2_2_1_2, leafChores410_2_2_1_3]) <;> omega

theorem nodeChores410_2_2_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 2, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_2_2_0, leafChores410_2_2_2_1, leafChores410_2_2_2_2, leafChores410_2_2_2_3]) <;> omega

theorem nodeChores410_2_2_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 2, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_2_3_0, leafChores410_2_2_3_1, leafChores410_2_2_3_2, leafChores410_2_2_3_3]) <;> omega

theorem nodeChores410_2_3_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 3, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_3_0_0, leafChores410_2_3_0_1, leafChores410_2_3_0_2, leafChores410_2_3_0_3]) <;> omega

theorem nodeChores410_2_3_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 3, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_3_1_0, leafChores410_2_3_1_1, leafChores410_2_3_1_2, leafChores410_2_3_1_3]) <;> omega

theorem nodeChores410_2_3_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 3, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_3_2_0, leafChores410_2_3_2_1, leafChores410_2_3_2_2, leafChores410_2_3_2_3]) <;> omega

theorem nodeChores410_2_3_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [2, 3, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [2, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_2_3_3_0, leafChores410_2_3_3_1, leafChores410_2_3_3_2, leafChores410_2_3_3_3]) <;> omega

theorem nodeChores410_3_0_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 0, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_0_0_0, leafChores410_3_0_0_1, leafChores410_3_0_0_2, leafChores410_3_0_0_3]) <;> omega

theorem nodeChores410_3_0_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 0, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_0_1_0, leafChores410_3_0_1_1, leafChores410_3_0_1_2, leafChores410_3_0_1_3]) <;> omega

theorem nodeChores410_3_0_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 0, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_0_2_0, leafChores410_3_0_2_1, leafChores410_3_0_2_2, leafChores410_3_0_2_3]) <;> omega

theorem nodeChores410_3_0_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 0, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_0_3_0, leafChores410_3_0_3_1, leafChores410_3_0_3_2, leafChores410_3_0_3_3]) <;> omega

theorem nodeChores410_3_1_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 1, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_1_0_0, leafChores410_3_1_0_1, leafChores410_3_1_0_2, leafChores410_3_1_0_3]) <;> omega

theorem nodeChores410_3_1_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 1, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_1_1_0, leafChores410_3_1_1_1, leafChores410_3_1_1_2, leafChores410_3_1_1_3]) <;> omega

theorem nodeChores410_3_1_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 1, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_1_2_0, leafChores410_3_1_2_1, leafChores410_3_1_2_2, leafChores410_3_1_2_3]) <;> omega

theorem nodeChores410_3_1_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 1, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_1_3_0, leafChores410_3_1_3_1, leafChores410_3_1_3_2, leafChores410_3_1_3_3]) <;> omega

theorem nodeChores410_3_2_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 2, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_2_0_0, leafChores410_3_2_0_1, leafChores410_3_2_0_2, leafChores410_3_2_0_3]) <;> omega

theorem nodeChores410_3_2_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 2, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_2_1_0, leafChores410_3_2_1_1, leafChores410_3_2_1_2, leafChores410_3_2_1_3]) <;> omega

theorem nodeChores410_3_2_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 2, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_2_2_0, leafChores410_3_2_2_1, leafChores410_3_2_2_2, leafChores410_3_2_2_3]) <;> omega

theorem nodeChores410_3_2_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 2, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_2_3_0, leafChores410_3_2_3_1, leafChores410_3_2_3_2, leafChores410_3_2_3_3]) <;> omega

theorem nodeChores410_3_3_0 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 3, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_3_0_0, leafChores410_3_3_0_1, leafChores410_3_3_0_2, leafChores410_3_3_0_3]) <;> omega

theorem nodeChores410_3_3_1 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 3, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_3_1_0, leafChores410_3_3_1_1, leafChores410_3_3_1_2, leafChores410_3_3_1_3]) <;> omega

theorem nodeChores410_3_3_2 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 3, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_3_2_0, leafChores410_3_3_2_1, leafChores410_3_3_2_2, leafChores410_3_3_2_3]) <;> omega

theorem nodeChores410_3_3_3 : chunkAll 4 7 (choresBad 15 14 VChores410 4) [3, 3, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 6 [3, 3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, leafChores410_3_3_3_0, leafChores410_3_3_3_1, leafChores410_3_3_3_2, leafChores410_3_3_3_3]) <;> omega

theorem nodeChores410_0_0 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [0, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [0, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_0_0_0, nodeChores410_0_0_1, nodeChores410_0_0_2, nodeChores410_0_0_3]) <;> omega

theorem nodeChores410_0_1 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [0, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [0, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_0_1_0, nodeChores410_0_1_1, nodeChores410_0_1_2, nodeChores410_0_1_3]) <;> omega

theorem nodeChores410_0_2 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [0, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [0, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_0_2_0, nodeChores410_0_2_1, nodeChores410_0_2_2, nodeChores410_0_2_3]) <;> omega

theorem nodeChores410_0_3 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [0, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [0, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_0_3_0, nodeChores410_0_3_1, nodeChores410_0_3_2, nodeChores410_0_3_3]) <;> omega

theorem nodeChores410_1_0 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [1, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [1, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_1_0_0, nodeChores410_1_0_1, nodeChores410_1_0_2, nodeChores410_1_0_3]) <;> omega

theorem nodeChores410_1_1 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [1, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [1, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_1_1_0, nodeChores410_1_1_1, nodeChores410_1_1_2, nodeChores410_1_1_3]) <;> omega

theorem nodeChores410_1_2 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [1, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [1, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_1_2_0, nodeChores410_1_2_1, nodeChores410_1_2_2, nodeChores410_1_2_3]) <;> omega

theorem nodeChores410_1_3 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [1, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [1, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_1_3_0, nodeChores410_1_3_1, nodeChores410_1_3_2, nodeChores410_1_3_3]) <;> omega

theorem nodeChores410_2_0 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [2, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [2, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_2_0_0, nodeChores410_2_0_1, nodeChores410_2_0_2, nodeChores410_2_0_3]) <;> omega

theorem nodeChores410_2_1 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [2, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [2, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_2_1_0, nodeChores410_2_1_1, nodeChores410_2_1_2, nodeChores410_2_1_3]) <;> omega

theorem nodeChores410_2_2 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [2, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [2, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_2_2_0, nodeChores410_2_2_1, nodeChores410_2_2_2, nodeChores410_2_2_3]) <;> omega

theorem nodeChores410_2_3 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [2, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [2, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_2_3_0, nodeChores410_2_3_1, nodeChores410_2_3_2, nodeChores410_2_3_3]) <;> omega

theorem nodeChores410_3_0 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [3, 0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [3, 0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_3_0_0, nodeChores410_3_0_1, nodeChores410_3_0_2, nodeChores410_3_0_3]) <;> omega

theorem nodeChores410_3_1 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [3, 1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [3, 1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_3_1_0, nodeChores410_3_1_1, nodeChores410_3_1_2, nodeChores410_3_1_3]) <;> omega

theorem nodeChores410_3_2 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [3, 2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [3, 2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_3_2_0, nodeChores410_3_2_1, nodeChores410_3_2_2, nodeChores410_3_2_3]) <;> omega

theorem nodeChores410_3_3 : chunkAll 4 8 (choresBad 15 14 VChores410 4) [3, 3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 7 [3, 3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_3_3_0, nodeChores410_3_3_1, nodeChores410_3_3_2, nodeChores410_3_3_3]) <;> omega

theorem nodeChores410_0 : chunkAll 4 9 (choresBad 15 14 VChores410 4) [0] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 8 [0]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_0_0, nodeChores410_0_1, nodeChores410_0_2, nodeChores410_0_3]) <;> omega

theorem nodeChores410_1 : chunkAll 4 9 (choresBad 15 14 VChores410 4) [1] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 8 [1]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_1_0, nodeChores410_1_1, nodeChores410_1_2, nodeChores410_1_3]) <;> omega

theorem nodeChores410_2 : chunkAll 4 9 (choresBad 15 14 VChores410 4) [2] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 8 [2]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_2_0, nodeChores410_2_1, nodeChores410_2_2, nodeChores410_2_3]) <;> omega

theorem nodeChores410_3 : chunkAll 4 9 (choresBad 15 14 VChores410 4) [3] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 8 [3]).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_3_0, nodeChores410_3_1, nodeChores410_3_2, nodeChores410_3_3]) <;> omega

theorem nodeChores410_root : chunkAll 4 10 (choresBad 15 14 VChores410 4) [] = true := by
  refine (chunkAll_succ (choresBad 15 14 VChores410 4) 9 []).trans ?_
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, List.cons_append, List.nil_append, Bool.and_true, Bool.true_and, nodeChores410_0, nodeChores410_1, nodeChores410_2, nodeChores410_3]) <;> omega

theorem all_bad_Chores410 : (codes 4 10).all (choresBad 15 14 VChores410 4) = true := by
  rw [← chunkAll_nil]; exact nodeChores410_root

end ResultsEfx
