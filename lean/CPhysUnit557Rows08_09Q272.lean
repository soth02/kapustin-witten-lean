import CPhysUnit557Rows08_09Data272

namespace CPhysUnit557Rows08_09Clearing272

theorem Q_sum (z : ℝ) (i j : Fin (24+24)) : Q z i j = (if i.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) ∧ j.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) then B557.pev (B557.pget B557.P_g0 (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf i.val) (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) ∧ j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pev (B557.pget B557.P_g1 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf i.val) (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) ∧ j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pev (B557.pget B557.P_g2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf i.val) (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) ∧ j.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) then B557.pev (B557.pget B557.P_g3 (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf i.val) (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([6, 45] : List ℕ) ∧ j.val ∈ ([6, 45] : List ℕ) then B557.pev (B557.pget B557.P_g4 (([6, 45] : List ℕ).idxOf i.val) (([6, 45] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([7, 23, 32, 46] : List ℕ) ∧ j.val ∈ ([7, 23, 32, 46] : List ℕ) then B557.pev (B557.pget B557.P_g5 (([7, 23, 32, 46] : List ℕ).idxOf i.val) (([7, 23, 32, 46] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([8, 22, 31, 47] : List ℕ) ∧ j.val ∈ ([8, 22, 31, 47] : List ℕ) then B557.pev (B557.pget B557.P_g6 (([8, 22, 31, 47] : List ℕ).idxOf i.val) (([8, 22, 31, 47] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([21, 30] : List ℕ) ∧ j.val ∈ ([21, 30] : List ℕ) then B557.pev (B557.pget B557.P_g7 (([21, 30] : List ℕ).idxOf i.val) (([21, 30] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) := by
  simp only [Q, sum8, add_assoc, add_zero]
  rfl

theorem Q_8_0 (z : ℝ) : Q z 8 0 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_1 (z : ℝ) : Q z 8 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_2 (z : ℝ) : Q z 8 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_3 (z : ℝ) : Q z 8 3 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_4 (z : ℝ) : Q z 8 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_5 (z : ℝ) : Q z 8 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_6 (z : ℝ) : Q z 8 6 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_7 (z : ℝ) : Q z 8 7 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_8_8 : B557.pget B557.P_g6 0 0 = [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] := rfl

theorem Q_8_8 (z : ℝ) : Q z 8 8 = B557.pev [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_8, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 0 0) z / 557 = _
  rw [coeff_8_8]

theorem Q_8_9 (z : ℝ) : Q z 8 9 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_10 (z : ℝ) : Q z 8 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_11 (z : ℝ) : Q z 8 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_12 (z : ℝ) : Q z 8 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_13 (z : ℝ) : Q z 8 13 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_14 (z : ℝ) : Q z 8 14 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_15 (z : ℝ) : Q z 8 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_16 (z : ℝ) : Q z 8 16 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_17 (z : ℝ) : Q z 8 17 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_18 (z : ℝ) : Q z 8 18 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_19 (z : ℝ) : Q z 8 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_20 (z : ℝ) : Q z 8 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_21 (z : ℝ) : Q z 8 21 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_8_22 : B557.pget B557.P_g6 0 1 = [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] := rfl

theorem Q_8_22 (z : ℝ) : Q z 8 22 = B557.pev [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_8, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 0 1) z / 557 = _
  rw [coeff_8_22]

theorem Q_8_23 (z : ℝ) : Q z 8 23 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_24 (z : ℝ) : Q z 8 24 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_25 (z : ℝ) : Q z 8 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_26 (z : ℝ) : Q z 8 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_27 (z : ℝ) : Q z 8 27 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_28 (z : ℝ) : Q z 8 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_29 (z : ℝ) : Q z 8 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_30 (z : ℝ) : Q z 8 30 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_8_31 : B557.pget B557.P_g6 0 2 = [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] := rfl

theorem Q_8_31 (z : ℝ) : Q z 8 31 = B557.pev [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_8, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 0 2) z / 557 = _
  rw [coeff_8_31]

theorem Q_8_32 (z : ℝ) : Q z 8 32 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_33 (z : ℝ) : Q z 8 33 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_34 (z : ℝ) : Q z 8 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_35 (z : ℝ) : Q z 8 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_36 (z : ℝ) : Q z 8 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_37 (z : ℝ) : Q z 8 37 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_38 (z : ℝ) : Q z 8 38 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_39 (z : ℝ) : Q z 8 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_40 (z : ℝ) : Q z 8 40 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_41 (z : ℝ) : Q z 8 41 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_42 (z : ℝ) : Q z 8 42 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_43 (z : ℝ) : Q z 8 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_44 (z : ℝ) : Q z 8 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_45 (z : ℝ) : Q z 8 45 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_8_46 (z : ℝ) : Q z 8 46 = 0 := by
  rw [Q_sum]
  norm_num only [val48_8, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_8_47 : B557.pget B557.P_g6 0 3 = [0, 0, 60048, 0, 1481184, 0, 17180400, 0, 124819776, 0, 638130096, 0, 2444233824, 0, 7289647056, 0, 17362038528, 0, 33596415648, 0, 53437675968, 0, 70396151904, 0, 77134671744, 0, 70396151904, 0, 53437675968, 0, 33596415648, 0, 17362038528, 0, 7289647056, 0, 2444233824, 0, 638130096, 0, 124819776, 0, 17180400, 0, 1481184, 0, 60048, 0, 0] := rfl

theorem Q_8_47 (z : ℝ) : Q z 8 47 = B557.pev [0, 0, 60048, 0, 1481184, 0, 17180400, 0, 124819776, 0, 638130096, 0, 2444233824, 0, 7289647056, 0, 17362038528, 0, 33596415648, 0, 53437675968, 0, 70396151904, 0, 77134671744, 0, 70396151904, 0, 53437675968, 0, 33596415648, 0, 17362038528, 0, 7289647056, 0, 2444233824, 0, 638130096, 0, 124819776, 0, 17180400, 0, 1481184, 0, 60048, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_8, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 0 3) z / 557 = _
  rw [coeff_8_47]

theorem Q_32_0 (z : ℝ) : Q z 32 0 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_1 (z : ℝ) : Q z 32 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_2 (z : ℝ) : Q z 32 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_3 (z : ℝ) : Q z 32 3 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_4 (z : ℝ) : Q z 32 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_5 (z : ℝ) : Q z 32 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_6 (z : ℝ) : Q z 32 6 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_32_7 : B557.pget B557.P_g5 2 0 = [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] := rfl

theorem Q_32_7 (z : ℝ) : Q z 32 7 = B557.pev [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_32, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 2 0) z / 557 = _
  rw [coeff_32_7]

theorem Q_32_8 (z : ℝ) : Q z 32 8 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_9 (z : ℝ) : Q z 32 9 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_10 (z : ℝ) : Q z 32 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_11 (z : ℝ) : Q z 32 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_12 (z : ℝ) : Q z 32 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_13 (z : ℝ) : Q z 32 13 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_14 (z : ℝ) : Q z 32 14 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_15 (z : ℝ) : Q z 32 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_16 (z : ℝ) : Q z 32 16 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_17 (z : ℝ) : Q z 32 17 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_18 (z : ℝ) : Q z 32 18 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_19 (z : ℝ) : Q z 32 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_20 (z : ℝ) : Q z 32 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_21 (z : ℝ) : Q z 32 21 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_22 (z : ℝ) : Q z 32 22 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_32_23 : B557.pget B557.P_g5 2 1 = [0, 0, -60048, 0, -1481184, 0, -17180400, 0, -124819776, 0, -638130096, 0, -2444233824, 0, -7289647056, 0, -17362038528, 0, -33596415648, 0, -53437675968, 0, -70396151904, 0, -77134671744, 0, -70396151904, 0, -53437675968, 0, -33596415648, 0, -17362038528, 0, -7289647056, 0, -2444233824, 0, -638130096, 0, -124819776, 0, -17180400, 0, -1481184, 0, -60048, 0, 0] := rfl

theorem Q_32_23 (z : ℝ) : Q z 32 23 = B557.pev [0, 0, -60048, 0, -1481184, 0, -17180400, 0, -124819776, 0, -638130096, 0, -2444233824, 0, -7289647056, 0, -17362038528, 0, -33596415648, 0, -53437675968, 0, -70396151904, 0, -77134671744, 0, -70396151904, 0, -53437675968, 0, -33596415648, 0, -17362038528, 0, -7289647056, 0, -2444233824, 0, -638130096, 0, -124819776, 0, -17180400, 0, -1481184, 0, -60048, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_32, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 2 1) z / 557 = _
  rw [coeff_32_23]

theorem Q_32_24 (z : ℝ) : Q z 32 24 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_25 (z : ℝ) : Q z 32 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_26 (z : ℝ) : Q z 32 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_27 (z : ℝ) : Q z 32 27 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_28 (z : ℝ) : Q z 32 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_29 (z : ℝ) : Q z 32 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_30 (z : ℝ) : Q z 32 30 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_31 (z : ℝ) : Q z 32 31 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_32_32 : B557.pget B557.P_g5 2 2 = [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] := rfl

theorem Q_32_32 (z : ℝ) : Q z 32 32 = B557.pev [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_32, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 2 2) z / 557 = _
  rw [coeff_32_32]

theorem Q_32_33 (z : ℝ) : Q z 32 33 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_34 (z : ℝ) : Q z 32 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_35 (z : ℝ) : Q z 32 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_36 (z : ℝ) : Q z 32 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_37 (z : ℝ) : Q z 32 37 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_38 (z : ℝ) : Q z 32 38 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_39 (z : ℝ) : Q z 32 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_40 (z : ℝ) : Q z 32 40 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_41 (z : ℝ) : Q z 32 41 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_42 (z : ℝ) : Q z 32 42 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_43 (z : ℝ) : Q z 32 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_44 (z : ℝ) : Q z 32 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_32_45 (z : ℝ) : Q z 32 45 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_32_46 : B557.pget B557.P_g5 2 3 = [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] := rfl

theorem Q_32_46 (z : ℝ) : Q z 32 46 = B557.pev [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_32, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 2 3) z / 557 = _
  rw [coeff_32_46]

theorem Q_32_47 (z : ℝ) : Q z 32 47 = 0 := by
  rw [Q_sum]
  norm_num only [val48_32, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_9_0 : B557.pget B557.P_g0 1 0 = [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] := rfl

theorem Q_9_0 (z : ℝ) : Q z 9 0 = B557.pev [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 0) z / 9677875000000000 = _
  rw [coeff_9_0]

theorem Q_9_1 (z : ℝ) : Q z 9 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_2 (z : ℝ) : Q z 9 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_3 (z : ℝ) : Q z 9 3 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_4 (z : ℝ) : Q z 9 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_5 (z : ℝ) : Q z 9 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_6 (z : ℝ) : Q z 9 6 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_7 (z : ℝ) : Q z 9 7 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_8 (z : ℝ) : Q z 9 8 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_9_9 : B557.pget B557.P_g0 1 1 = [195781500000000000, 0, 3115730310525000000, 38385088038612000000, -270930751252180116693, 2711880283020155755776, -18687760965019444743896, 123762791567617705951104, -684903395633410734740334, 3300551828590849682752896, -13584821551881297281760088, 48499914292805474902695680, -150311845043068351157347313, 407133277556466912889305856, -963857935237264622736428128, 1993908865231322714794372096, -3581793307937222088404224552, 5521247440310846384159883264, -7108759943338273400795667744, 7180944021733352478946533376, -4572643589446462563157779514, -1014443590048868308001829888, 8315752336667014173781891696, -14628334263852206319591420160, 17139061789139181462179833132, -14628334263852206319591420160, 8315752336667014173781891696, -1014443590048868308001829888, -4572643589446462563157779514, 7180944021733352478946533376, -7108759943338273400795667744, 5521247440310846384159883264, -3581793307937222088404224552, 1993908865231322714794372096, -963857935237264622736428128, 407133277556466912889305856, -150311845043068351157347313, 48499914292805474902695680, -13584821551881297281760088, 3300551828590849682752896, -684903395633410734740334, 123762791567617705951104, -18687760965019444743896, 2711880283020155755776, -270930751252180116693, 38385088038612000000, 3115730310525000000, 0, 195781500000000000] := rfl

theorem Q_9_9 (z : ℝ) : Q z 9 9 = B557.pev [195781500000000000, 0, 3115730310525000000, 38385088038612000000, -270930751252180116693, 2711880283020155755776, -18687760965019444743896, 123762791567617705951104, -684903395633410734740334, 3300551828590849682752896, -13584821551881297281760088, 48499914292805474902695680, -150311845043068351157347313, 407133277556466912889305856, -963857935237264622736428128, 1993908865231322714794372096, -3581793307937222088404224552, 5521247440310846384159883264, -7108759943338273400795667744, 7180944021733352478946533376, -4572643589446462563157779514, -1014443590048868308001829888, 8315752336667014173781891696, -14628334263852206319591420160, 17139061789139181462179833132, -14628334263852206319591420160, 8315752336667014173781891696, -1014443590048868308001829888, -4572643589446462563157779514, 7180944021733352478946533376, -7108759943338273400795667744, 5521247440310846384159883264, -3581793307937222088404224552, 1993908865231322714794372096, -963857935237264622736428128, 407133277556466912889305856, -150311845043068351157347313, 48499914292805474902695680, -13584821551881297281760088, 3300551828590849682752896, -684903395633410734740334, 123762791567617705951104, -18687760965019444743896, 2711880283020155755776, -270930751252180116693, 38385088038612000000, 3115730310525000000, 0, 195781500000000000] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 1) z / 9677875000000000 = _
  rw [coeff_9_9]

theorem Q_9_10 (z : ℝ) : Q z 9 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_11 (z : ℝ) : Q z 9 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_12 (z : ℝ) : Q z 9 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_13 (z : ℝ) : Q z 9 13 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_9_14 : B557.pget B557.P_g0 1 2 = [174201750000000000, 0, 6671521483326000000, -19797528580074000000, 247437294417096069096, -1402761000709760431608, 10443515887600292065824, -62769108022916042992968, 348682264753216509527600, -1648136006306391244361992, 6773904445545718217303840, -24036083750312160987557944, 74287447158763338654953928, -200228709971965847558266080, 471849496728797453327677952, -970239691344126771835490464, 1731691312717584530953536064, -2648274890815417717783241504, 3377022759269984929358955904, -3360446151901210148680536800, 2057659314314475269763470928, 653739958976932356603243632, -4151680289253921297597916224, 7156105570314713375171635728, -8345598553754790948443289824, 7156105570314713375171635728, -4151680289253921297597916224, 653739958976932356603243632, 2057659314314475269763470928, -3360446151901210148680536800, 3377022759269984929358955904, -2648274890815417717783241504, 1731691312717584530953536064, -970239691344126771835490464, 471849496728797453327677952, -200228709971965847558266080, 74287447158763338654953928, -24036083750312160987557944, 6773904445545718217303840, -1648136006306391244361992, 348682264753216509527600, -62769108022916042992968, 10443515887600292065824, -1402761000709760431608, 247437294417096069096, -19797528580074000000, 6671521483326000000, 0, 174201750000000000] := rfl

theorem Q_9_14 (z : ℝ) : Q z 9 14 = B557.pev [174201750000000000, 0, 6671521483326000000, -19797528580074000000, 247437294417096069096, -1402761000709760431608, 10443515887600292065824, -62769108022916042992968, 348682264753216509527600, -1648136006306391244361992, 6773904445545718217303840, -24036083750312160987557944, 74287447158763338654953928, -200228709971965847558266080, 471849496728797453327677952, -970239691344126771835490464, 1731691312717584530953536064, -2648274890815417717783241504, 3377022759269984929358955904, -3360446151901210148680536800, 2057659314314475269763470928, 653739958976932356603243632, -4151680289253921297597916224, 7156105570314713375171635728, -8345598553754790948443289824, 7156105570314713375171635728, -4151680289253921297597916224, 653739958976932356603243632, 2057659314314475269763470928, -3360446151901210148680536800, 3377022759269984929358955904, -2648274890815417717783241504, 1731691312717584530953536064, -970239691344126771835490464, 471849496728797453327677952, -200228709971965847558266080, 74287447158763338654953928, -24036083750312160987557944, 6773904445545718217303840, -1648136006306391244361992, 348682264753216509527600, -62769108022916042992968, 10443515887600292065824, -1402761000709760431608, 247437294417096069096, -19797528580074000000, 6671521483326000000, 0, 174201750000000000] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 2) z / 9677875000000000 = _
  rw [coeff_9_14]

theorem Q_9_15 (z : ℝ) : Q z 9 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_9_16 : B557.pget B557.P_g0 1 3 = [-174201750000000000, 0, -6671521483326000000, 19797528580074000000, -247437294417096069096, 1402761000709760431608, -10443515887600292065824, 62769108022916042992968, -348682264753216509527600, 1648136006306391244361992, -6773904445545718217303840, 24036083750312160987557944, -74287447158763338654953928, 200228709971965847558266080, -471849496728797453327677952, 970239691344126771835490464, -1731691312717584530953536064, 2648274890815417717783241504, -3377022759269984929358955904, 3360446151901210148680536800, -2057659314314475269763470928, -653739958976932356603243632, 4151680289253921297597916224, -7156105570314713375171635728, 8345598553754790948443289824, -7156105570314713375171635728, 4151680289253921297597916224, -653739958976932356603243632, -2057659314314475269763470928, 3360446151901210148680536800, -3377022759269984929358955904, 2648274890815417717783241504, -1731691312717584530953536064, 970239691344126771835490464, -471849496728797453327677952, 200228709971965847558266080, -74287447158763338654953928, 24036083750312160987557944, -6773904445545718217303840, 1648136006306391244361992, -348682264753216509527600, 62769108022916042992968, -10443515887600292065824, 1402761000709760431608, -247437294417096069096, 19797528580074000000, -6671521483326000000, 0, -174201750000000000] := rfl

theorem Q_9_16 (z : ℝ) : Q z 9 16 = B557.pev [-174201750000000000, 0, -6671521483326000000, 19797528580074000000, -247437294417096069096, 1402761000709760431608, -10443515887600292065824, 62769108022916042992968, -348682264753216509527600, 1648136006306391244361992, -6773904445545718217303840, 24036083750312160987557944, -74287447158763338654953928, 200228709971965847558266080, -471849496728797453327677952, 970239691344126771835490464, -1731691312717584530953536064, 2648274890815417717783241504, -3377022759269984929358955904, 3360446151901210148680536800, -2057659314314475269763470928, -653739958976932356603243632, 4151680289253921297597916224, -7156105570314713375171635728, 8345598553754790948443289824, -7156105570314713375171635728, 4151680289253921297597916224, -653739958976932356603243632, -2057659314314475269763470928, 3360446151901210148680536800, -3377022759269984929358955904, 2648274890815417717783241504, -1731691312717584530953536064, 970239691344126771835490464, -471849496728797453327677952, 200228709971965847558266080, -74287447158763338654953928, 24036083750312160987557944, -6773904445545718217303840, 1648136006306391244361992, -348682264753216509527600, 62769108022916042992968, -10443515887600292065824, 1402761000709760431608, -247437294417096069096, 19797528580074000000, -6671521483326000000, 0, -174201750000000000] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 3) z / 9677875000000000 = _
  rw [coeff_9_16]

theorem Q_9_17 (z : ℝ) : Q z 9 17 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_18 (z : ℝ) : Q z 9 18 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_19 (z : ℝ) : Q z 9 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_20 (z : ℝ) : Q z 9 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_21 (z : ℝ) : Q z 9 21 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_22 (z : ℝ) : Q z 9 22 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_23 (z : ℝ) : Q z 9 23 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_24 (z : ℝ) : Q z 9 24 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_25 (z : ℝ) : Q z 9 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_26 (z : ℝ) : Q z 9 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_9_27 : B557.pget B557.P_g0 1 4 = [0, 0, -288345704670000000, 2369304065610000000, -18969970319093256324, 135349351258015513008, -901803834523562481136, 5813307258463686291216, -29974029680523132644152, 126918638186180762321808, -427308919408830517455472, 1150126594523122601845040, -2341725058863832568262708, 3037383523265247051174720, 411252546538165994088384, -15908778441175802242871744, 54114710470079451148106592, -120930469278418831382988480, 202680967513013569520822080, -256239175637078130215834432, 218168980498971439720699064, -46607381495166228010512736, -228910528366735403355577120, 492790434329685284525061600, -602353196639106901400078416, 492790434329685284525061600, -228910528366735403355577120, -46607381495166228010512736, 218168980498971439720699064, -256239175637078130215834432, 202680967513013569520822080, -120930469278418831382988480, 54114710470079451148106592, -15908778441175802242871744, 411252546538165994088384, 3037383523265247051174720, -2341725058863832568262708, 1150126594523122601845040, -427308919408830517455472, 126918638186180762321808, -29974029680523132644152, 5813307258463686291216, -901803834523562481136, 135349351258015513008, -18969970319093256324, 2369304065610000000, -288345704670000000, 0, 0] := rfl

theorem Q_9_27 (z : ℝ) : Q z 9 27 = B557.pev [0, 0, -288345704670000000, 2369304065610000000, -18969970319093256324, 135349351258015513008, -901803834523562481136, 5813307258463686291216, -29974029680523132644152, 126918638186180762321808, -427308919408830517455472, 1150126594523122601845040, -2341725058863832568262708, 3037383523265247051174720, 411252546538165994088384, -15908778441175802242871744, 54114710470079451148106592, -120930469278418831382988480, 202680967513013569520822080, -256239175637078130215834432, 218168980498971439720699064, -46607381495166228010512736, -228910528366735403355577120, 492790434329685284525061600, -602353196639106901400078416, 492790434329685284525061600, -228910528366735403355577120, -46607381495166228010512736, 218168980498971439720699064, -256239175637078130215834432, 202680967513013569520822080, -120930469278418831382988480, 54114710470079451148106592, -15908778441175802242871744, 411252546538165994088384, 3037383523265247051174720, -2341725058863832568262708, 1150126594523122601845040, -427308919408830517455472, 126918638186180762321808, -29974029680523132644152, 5813307258463686291216, -901803834523562481136, 135349351258015513008, -18969970319093256324, 2369304065610000000, -288345704670000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 4) z / 9677875000000000 = _
  rw [coeff_9_27]

theorem Q_9_28 (z : ℝ) : Q z 9 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_29 (z : ℝ) : Q z 9 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_30 (z : ℝ) : Q z 9 30 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_31 (z : ℝ) : Q z 9 31 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_32 (z : ℝ) : Q z 9 32 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_33 (z : ℝ) : Q z 9 33 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_34 (z : ℝ) : Q z 9 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_35 (z : ℝ) : Q z 9 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_36 (z : ℝ) : Q z 9 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_9_37 : B557.pget B557.P_g0 1 5 = [0, 0, 1097065483326000000, -19797528580074000000, 177059787417096069096, -1402761000709760431608, 9936240391600292065824, -62769108022916042992968, 346273751357716509527600, -1648136006306391244361992, 6765838207713718217303840, -24036083750312160987557944, 74267813227924338654953928, -200228709971965847558266080, 471814862633669453327677952, -970239691344126771835490464, 1731649618748134280953536064, -2648274890815417717783241504, 3376997551579952929358955904, -3360446151901210148680536800, 2057677769944677269763470928, 653739958976932356603243632, -4151611868380977297597916224, 7156105570314713375171635728, -8345507851084407948443289824, 7156105570314713375171635728, -4151611868380977297597916224, 653739958976932356603243632, 2057677769944677269763470928, -3360446151901210148680536800, 3376997551579952929358955904, -2648274890815417717783241504, 1731649618748134280953536064, -970239691344126771835490464, 471814862633669453327677952, -200228709971965847558266080, 74267813227924338654953928, -24036083750312160987557944, 6765838207713718217303840, -1648136006306391244361992, 346273751357716509527600, -62769108022916042992968, 9936240391600292065824, -1402761000709760431608, 177059787417096069096, -19797528580074000000, 1097065483326000000, 0, 0] := rfl

theorem Q_9_37 (z : ℝ) : Q z 9 37 = B557.pev [0, 0, 1097065483326000000, -19797528580074000000, 177059787417096069096, -1402761000709760431608, 9936240391600292065824, -62769108022916042992968, 346273751357716509527600, -1648136006306391244361992, 6765838207713718217303840, -24036083750312160987557944, 74267813227924338654953928, -200228709971965847558266080, 471814862633669453327677952, -970239691344126771835490464, 1731649618748134280953536064, -2648274890815417717783241504, 3376997551579952929358955904, -3360446151901210148680536800, 2057677769944677269763470928, 653739958976932356603243632, -4151611868380977297597916224, 7156105570314713375171635728, -8345507851084407948443289824, 7156105570314713375171635728, -4151611868380977297597916224, 653739958976932356603243632, 2057677769944677269763470928, -3360446151901210148680536800, 3376997551579952929358955904, -2648274890815417717783241504, 1731649618748134280953536064, -970239691344126771835490464, 471814862633669453327677952, -200228709971965847558266080, 74267813227924338654953928, -24036083750312160987557944, 6765838207713718217303840, -1648136006306391244361992, 346273751357716509527600, -62769108022916042992968, 9936240391600292065824, -1402761000709760431608, 177059787417096069096, -19797528580074000000, 1097065483326000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 5) z / 9677875000000000 = _
  rw [coeff_9_37]

theorem Q_9_38 (z : ℝ) : Q z 9 38 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_39 (z : ℝ) : Q z 9 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_40 (z : ℝ) : Q z 9 40 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_9_41 : B557.pget B557.P_g0 1 6 = [0, 0, 1097065483326000000, -19797528580074000000, 177059787417096069096, -1402761000709760431608, 9936240391600292065824, -62769108022916042992968, 346273751357716509527600, -1648136006306391244361992, 6765838207713718217303840, -24036083750312160987557944, 74267813227924338654953928, -200228709971965847558266080, 471814862633669453327677952, -970239691344126771835490464, 1731649618748134280953536064, -2648274890815417717783241504, 3376997551579952929358955904, -3360446151901210148680536800, 2057677769944677269763470928, 653739958976932356603243632, -4151611868380977297597916224, 7156105570314713375171635728, -8345507851084407948443289824, 7156105570314713375171635728, -4151611868380977297597916224, 653739958976932356603243632, 2057677769944677269763470928, -3360446151901210148680536800, 3376997551579952929358955904, -2648274890815417717783241504, 1731649618748134280953536064, -970239691344126771835490464, 471814862633669453327677952, -200228709971965847558266080, 74267813227924338654953928, -24036083750312160987557944, 6765838207713718217303840, -1648136006306391244361992, 346273751357716509527600, -62769108022916042992968, 9936240391600292065824, -1402761000709760431608, 177059787417096069096, -19797528580074000000, 1097065483326000000, 0, 0] := rfl

theorem Q_9_41 (z : ℝ) : Q z 9 41 = B557.pev [0, 0, 1097065483326000000, -19797528580074000000, 177059787417096069096, -1402761000709760431608, 9936240391600292065824, -62769108022916042992968, 346273751357716509527600, -1648136006306391244361992, 6765838207713718217303840, -24036083750312160987557944, 74267813227924338654953928, -200228709971965847558266080, 471814862633669453327677952, -970239691344126771835490464, 1731649618748134280953536064, -2648274890815417717783241504, 3376997551579952929358955904, -3360446151901210148680536800, 2057677769944677269763470928, 653739958976932356603243632, -4151611868380977297597916224, 7156105570314713375171635728, -8345507851084407948443289824, 7156105570314713375171635728, -4151611868380977297597916224, 653739958976932356603243632, 2057677769944677269763470928, -3360446151901210148680536800, 3376997551579952929358955904, -2648274890815417717783241504, 1731649618748134280953536064, -970239691344126771835490464, 471814862633669453327677952, -200228709971965847558266080, 74267813227924338654953928, -24036083750312160987557944, 6765838207713718217303840, -1648136006306391244361992, 346273751357716509527600, -62769108022916042992968, 9936240391600292065824, -1402761000709760431608, 177059787417096069096, -19797528580074000000, 1097065483326000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 6) z / 9677875000000000 = _
  rw [coeff_9_41]

theorem coeff_9_42 : B557.pget B557.P_g0 1 7 = [0, 0, -3376959689475000000, 38385088038612000000, -375605257252180116693, 2711880283020155755776, -19727431203019444743896, 123762791567617705951104, -691969318436410734740334, 3300551828590849682752896, -13619853417471297281760088, 48499914292805474902695680, -150444108116446351157347313, 407133277556466912889305856, -964249788787018622736428128, 1993908865231322714794372096, -3582723957376008588404224552, 5521247440310846384159883264, -7110558947025781400795667744, 7180944021733352478946533376, -4575504358827538563157779514, -1014443590048868308001829888, 8311983615028090173781891696, -14628334263852206319591420160, 17134932180702435462179833132, -14628334263852206319591420160, 8311983615028090173781891696, -1014443590048868308001829888, -4575504358827538563157779514, 7180944021733352478946533376, -7110558947025781400795667744, 5521247440310846384159883264, -3582723957376008588404224552, 1993908865231322714794372096, -964249788787018622736428128, 407133277556466912889305856, -150444108116446351157347313, 48499914292805474902695680, -13619853417471297281760088, 3300551828590849682752896, -691969318436410734740334, 123762791567617705951104, -19727431203019444743896, 2711880283020155755776, -375605257252180116693, 38385088038612000000, -3376959689475000000, 0, 0] := rfl

theorem Q_9_42 (z : ℝ) : Q z 9 42 = B557.pev [0, 0, -3376959689475000000, 38385088038612000000, -375605257252180116693, 2711880283020155755776, -19727431203019444743896, 123762791567617705951104, -691969318436410734740334, 3300551828590849682752896, -13619853417471297281760088, 48499914292805474902695680, -150444108116446351157347313, 407133277556466912889305856, -964249788787018622736428128, 1993908865231322714794372096, -3582723957376008588404224552, 5521247440310846384159883264, -7110558947025781400795667744, 7180944021733352478946533376, -4575504358827538563157779514, -1014443590048868308001829888, 8311983615028090173781891696, -14628334263852206319591420160, 17134932180702435462179833132, -14628334263852206319591420160, 8311983615028090173781891696, -1014443590048868308001829888, -4575504358827538563157779514, 7180944021733352478946533376, -7110558947025781400795667744, 5521247440310846384159883264, -3582723957376008588404224552, 1993908865231322714794372096, -964249788787018622736428128, 407133277556466912889305856, -150444108116446351157347313, 48499914292805474902695680, -13619853417471297281760088, 3300551828590849682752896, -691969318436410734740334, 123762791567617705951104, -19727431203019444743896, 2711880283020155755776, -375605257252180116693, 38385088038612000000, -3376959689475000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_9, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g0 1 7) z / 9677875000000000 = _
  rw [coeff_9_42]

theorem Q_9_43 (z : ℝ) : Q z 9 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_44 (z : ℝ) : Q z 9 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_45 (z : ℝ) : Q z 9 45 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_46 (z : ℝ) : Q z 9 46 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_9_47 (z : ℝ) : Q z 9 47 = 0 := by
  rw [Q_sum]
  norm_num only [val48_9, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_0 (z : ℝ) : Q z 33 0 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_1 (z : ℝ) : Q z 33 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_2 (z : ℝ) : Q z 33 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_33_3 : B557.pget B557.P_g3 5 0 = [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] := rfl

theorem Q_33_3 (z : ℝ) : Q z 33 3 = B557.pev [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 0) z / 9677875000000000 = _
  rw [coeff_33_3]

theorem Q_33_4 (z : ℝ) : Q z 33 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_5 (z : ℝ) : Q z 33 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_6 (z : ℝ) : Q z 33 6 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_7 (z : ℝ) : Q z 33 7 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_8 (z : ℝ) : Q z 33 8 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_9 (z : ℝ) : Q z 33 9 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_10 (z : ℝ) : Q z 33 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_11 (z : ℝ) : Q z 33 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_12 (z : ℝ) : Q z 33 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_33_13 : B557.pget B557.P_g3 5 1 = [0, 0, -1097065483326000000, 19797528580074000000, -177059787417096069096, 1402761000709760431608, -9936240391600292065824, 62769108022916042992968, -346273751357716509527600, 1648136006306391244361992, -6765838207713718217303840, 24036083750312160987557944, -74267813227924338654953928, 200228709971965847558266080, -471814862633669453327677952, 970239691344126771835490464, -1731649618748134280953536064, 2648274890815417717783241504, -3376997551579952929358955904, 3360446151901210148680536800, -2057677769944677269763470928, -653739958976932356603243632, 4151611868380977297597916224, -7156105570314713375171635728, 8345507851084407948443289824, -7156105570314713375171635728, 4151611868380977297597916224, -653739958976932356603243632, -2057677769944677269763470928, 3360446151901210148680536800, -3376997551579952929358955904, 2648274890815417717783241504, -1731649618748134280953536064, 970239691344126771835490464, -471814862633669453327677952, 200228709971965847558266080, -74267813227924338654953928, 24036083750312160987557944, -6765838207713718217303840, 1648136006306391244361992, -346273751357716509527600, 62769108022916042992968, -9936240391600292065824, 1402761000709760431608, -177059787417096069096, 19797528580074000000, -1097065483326000000, 0, 0] := rfl

theorem Q_33_13 (z : ℝ) : Q z 33 13 = B557.pev [0, 0, -1097065483326000000, 19797528580074000000, -177059787417096069096, 1402761000709760431608, -9936240391600292065824, 62769108022916042992968, -346273751357716509527600, 1648136006306391244361992, -6765838207713718217303840, 24036083750312160987557944, -74267813227924338654953928, 200228709971965847558266080, -471814862633669453327677952, 970239691344126771835490464, -1731649618748134280953536064, 2648274890815417717783241504, -3376997551579952929358955904, 3360446151901210148680536800, -2057677769944677269763470928, -653739958976932356603243632, 4151611868380977297597916224, -7156105570314713375171635728, 8345507851084407948443289824, -7156105570314713375171635728, 4151611868380977297597916224, -653739958976932356603243632, -2057677769944677269763470928, 3360446151901210148680536800, -3376997551579952929358955904, 2648274890815417717783241504, -1731649618748134280953536064, 970239691344126771835490464, -471814862633669453327677952, 200228709971965847558266080, -74267813227924338654953928, 24036083750312160987557944, -6765838207713718217303840, 1648136006306391244361992, -346273751357716509527600, 62769108022916042992968, -9936240391600292065824, 1402761000709760431608, -177059787417096069096, 19797528580074000000, -1097065483326000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 1) z / 9677875000000000 = _
  rw [coeff_33_13]

theorem Q_33_14 (z : ℝ) : Q z 33 14 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_15 (z : ℝ) : Q z 33 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_16 (z : ℝ) : Q z 33 16 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_33_17 : B557.pget B557.P_g3 5 2 = [0, 0, -1097065483326000000, 19797528580074000000, -177059787417096069096, 1402761000709760431608, -9936240391600292065824, 62769108022916042992968, -346273751357716509527600, 1648136006306391244361992, -6765838207713718217303840, 24036083750312160987557944, -74267813227924338654953928, 200228709971965847558266080, -471814862633669453327677952, 970239691344126771835490464, -1731649618748134280953536064, 2648274890815417717783241504, -3376997551579952929358955904, 3360446151901210148680536800, -2057677769944677269763470928, -653739958976932356603243632, 4151611868380977297597916224, -7156105570314713375171635728, 8345507851084407948443289824, -7156105570314713375171635728, 4151611868380977297597916224, -653739958976932356603243632, -2057677769944677269763470928, 3360446151901210148680536800, -3376997551579952929358955904, 2648274890815417717783241504, -1731649618748134280953536064, 970239691344126771835490464, -471814862633669453327677952, 200228709971965847558266080, -74267813227924338654953928, 24036083750312160987557944, -6765838207713718217303840, 1648136006306391244361992, -346273751357716509527600, 62769108022916042992968, -9936240391600292065824, 1402761000709760431608, -177059787417096069096, 19797528580074000000, -1097065483326000000, 0, 0] := rfl

theorem Q_33_17 (z : ℝ) : Q z 33 17 = B557.pev [0, 0, -1097065483326000000, 19797528580074000000, -177059787417096069096, 1402761000709760431608, -9936240391600292065824, 62769108022916042992968, -346273751357716509527600, 1648136006306391244361992, -6765838207713718217303840, 24036083750312160987557944, -74267813227924338654953928, 200228709971965847558266080, -471814862633669453327677952, 970239691344126771835490464, -1731649618748134280953536064, 2648274890815417717783241504, -3376997551579952929358955904, 3360446151901210148680536800, -2057677769944677269763470928, -653739958976932356603243632, 4151611868380977297597916224, -7156105570314713375171635728, 8345507851084407948443289824, -7156105570314713375171635728, 4151611868380977297597916224, -653739958976932356603243632, -2057677769944677269763470928, 3360446151901210148680536800, -3376997551579952929358955904, 2648274890815417717783241504, -1731649618748134280953536064, 970239691344126771835490464, -471814862633669453327677952, 200228709971965847558266080, -74267813227924338654953928, 24036083750312160987557944, -6765838207713718217303840, 1648136006306391244361992, -346273751357716509527600, 62769108022916042992968, -9936240391600292065824, 1402761000709760431608, -177059787417096069096, 19797528580074000000, -1097065483326000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 2) z / 9677875000000000 = _
  rw [coeff_33_17]

theorem coeff_33_18 : B557.pget B557.P_g3 5 3 = [0, 0, 3376959689475000000, -38385088038612000000, 375605257252180116693, -2711880283020155755776, 19727431203019444743896, -123762791567617705951104, 691969318436410734740334, -3300551828590849682752896, 13619853417471297281760088, -48499914292805474902695680, 150444108116446351157347313, -407133277556466912889305856, 964249788787018622736428128, -1993908865231322714794372096, 3582723957376008588404224552, -5521247440310846384159883264, 7110558947025781400795667744, -7180944021733352478946533376, 4575504358827538563157779514, 1014443590048868308001829888, -8311983615028090173781891696, 14628334263852206319591420160, -17134932180702435462179833132, 14628334263852206319591420160, -8311983615028090173781891696, 1014443590048868308001829888, 4575504358827538563157779514, -7180944021733352478946533376, 7110558947025781400795667744, -5521247440310846384159883264, 3582723957376008588404224552, -1993908865231322714794372096, 964249788787018622736428128, -407133277556466912889305856, 150444108116446351157347313, -48499914292805474902695680, 13619853417471297281760088, -3300551828590849682752896, 691969318436410734740334, -123762791567617705951104, 19727431203019444743896, -2711880283020155755776, 375605257252180116693, -38385088038612000000, 3376959689475000000, 0, 0] := rfl

theorem Q_33_18 (z : ℝ) : Q z 33 18 = B557.pev [0, 0, 3376959689475000000, -38385088038612000000, 375605257252180116693, -2711880283020155755776, 19727431203019444743896, -123762791567617705951104, 691969318436410734740334, -3300551828590849682752896, 13619853417471297281760088, -48499914292805474902695680, 150444108116446351157347313, -407133277556466912889305856, 964249788787018622736428128, -1993908865231322714794372096, 3582723957376008588404224552, -5521247440310846384159883264, 7110558947025781400795667744, -7180944021733352478946533376, 4575504358827538563157779514, 1014443590048868308001829888, -8311983615028090173781891696, 14628334263852206319591420160, -17134932180702435462179833132, 14628334263852206319591420160, -8311983615028090173781891696, 1014443590048868308001829888, 4575504358827538563157779514, -7180944021733352478946533376, 7110558947025781400795667744, -5521247440310846384159883264, 3582723957376008588404224552, -1993908865231322714794372096, 964249788787018622736428128, -407133277556466912889305856, 150444108116446351157347313, -48499914292805474902695680, 13619853417471297281760088, -3300551828590849682752896, 691969318436410734740334, -123762791567617705951104, 19727431203019444743896, -2711880283020155755776, 375605257252180116693, -38385088038612000000, 3376959689475000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 3) z / 9677875000000000 = _
  rw [coeff_33_18]

theorem Q_33_19 (z : ℝ) : Q z 33 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_20 (z : ℝ) : Q z 33 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_21 (z : ℝ) : Q z 33 21 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_22 (z : ℝ) : Q z 33 22 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_23 (z : ℝ) : Q z 33 23 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_33_24 : B557.pget B557.P_g3 5 4 = [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] := rfl

theorem Q_33_24 (z : ℝ) : Q z 33 24 = B557.pev [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 4) z / 9677875000000000 = _
  rw [coeff_33_24]

theorem Q_33_25 (z : ℝ) : Q z 33 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_26 (z : ℝ) : Q z 33 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_27 (z : ℝ) : Q z 33 27 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_28 (z : ℝ) : Q z 33 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_29 (z : ℝ) : Q z 33 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_30 (z : ℝ) : Q z 33 30 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_31 (z : ℝ) : Q z 33 31 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_32 (z : ℝ) : Q z 33 32 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_33_33 : B557.pget B557.P_g3 5 5 = [195781500000000000, 0, 3115730310525000000, 38385088038612000000, -270930751252180116693, 2711880283020155755776, -18687760965019444743896, 123762791567617705951104, -684903395633410734740334, 3300551828590849682752896, -13584821551881297281760088, 48499914292805474902695680, -150311845043068351157347313, 407133277556466912889305856, -963857935237264622736428128, 1993908865231322714794372096, -3581793307937222088404224552, 5521247440310846384159883264, -7108759943338273400795667744, 7180944021733352478946533376, -4572643589446462563157779514, -1014443590048868308001829888, 8315752336667014173781891696, -14628334263852206319591420160, 17139061789139181462179833132, -14628334263852206319591420160, 8315752336667014173781891696, -1014443590048868308001829888, -4572643589446462563157779514, 7180944021733352478946533376, -7108759943338273400795667744, 5521247440310846384159883264, -3581793307937222088404224552, 1993908865231322714794372096, -963857935237264622736428128, 407133277556466912889305856, -150311845043068351157347313, 48499914292805474902695680, -13584821551881297281760088, 3300551828590849682752896, -684903395633410734740334, 123762791567617705951104, -18687760965019444743896, 2711880283020155755776, -270930751252180116693, 38385088038612000000, 3115730310525000000, 0, 195781500000000000] := rfl

theorem Q_33_33 (z : ℝ) : Q z 33 33 = B557.pev [195781500000000000, 0, 3115730310525000000, 38385088038612000000, -270930751252180116693, 2711880283020155755776, -18687760965019444743896, 123762791567617705951104, -684903395633410734740334, 3300551828590849682752896, -13584821551881297281760088, 48499914292805474902695680, -150311845043068351157347313, 407133277556466912889305856, -963857935237264622736428128, 1993908865231322714794372096, -3581793307937222088404224552, 5521247440310846384159883264, -7108759943338273400795667744, 7180944021733352478946533376, -4572643589446462563157779514, -1014443590048868308001829888, 8315752336667014173781891696, -14628334263852206319591420160, 17139061789139181462179833132, -14628334263852206319591420160, 8315752336667014173781891696, -1014443590048868308001829888, -4572643589446462563157779514, 7180944021733352478946533376, -7108759943338273400795667744, 5521247440310846384159883264, -3581793307937222088404224552, 1993908865231322714794372096, -963857935237264622736428128, 407133277556466912889305856, -150311845043068351157347313, 48499914292805474902695680, -13584821551881297281760088, 3300551828590849682752896, -684903395633410734740334, 123762791567617705951104, -18687760965019444743896, 2711880283020155755776, -270930751252180116693, 38385088038612000000, 3115730310525000000, 0, 195781500000000000] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 5) z / 9677875000000000 = _
  rw [coeff_33_33]

theorem Q_33_34 (z : ℝ) : Q z 33 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_35 (z : ℝ) : Q z 33 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_36 (z : ℝ) : Q z 33 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_37 (z : ℝ) : Q z 33 37 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_33_38 : B557.pget B557.P_g3 5 6 = [174201750000000000, 0, 6671521483326000000, -19797528580074000000, 247437294417096069096, -1402761000709760431608, 10443515887600292065824, -62769108022916042992968, 348682264753216509527600, -1648136006306391244361992, 6773904445545718217303840, -24036083750312160987557944, 74287447158763338654953928, -200228709971965847558266080, 471849496728797453327677952, -970239691344126771835490464, 1731691312717584530953536064, -2648274890815417717783241504, 3377022759269984929358955904, -3360446151901210148680536800, 2057659314314475269763470928, 653739958976932356603243632, -4151680289253921297597916224, 7156105570314713375171635728, -8345598553754790948443289824, 7156105570314713375171635728, -4151680289253921297597916224, 653739958976932356603243632, 2057659314314475269763470928, -3360446151901210148680536800, 3377022759269984929358955904, -2648274890815417717783241504, 1731691312717584530953536064, -970239691344126771835490464, 471849496728797453327677952, -200228709971965847558266080, 74287447158763338654953928, -24036083750312160987557944, 6773904445545718217303840, -1648136006306391244361992, 348682264753216509527600, -62769108022916042992968, 10443515887600292065824, -1402761000709760431608, 247437294417096069096, -19797528580074000000, 6671521483326000000, 0, 174201750000000000] := rfl

theorem Q_33_38 (z : ℝ) : Q z 33 38 = B557.pev [174201750000000000, 0, 6671521483326000000, -19797528580074000000, 247437294417096069096, -1402761000709760431608, 10443515887600292065824, -62769108022916042992968, 348682264753216509527600, -1648136006306391244361992, 6773904445545718217303840, -24036083750312160987557944, 74287447158763338654953928, -200228709971965847558266080, 471849496728797453327677952, -970239691344126771835490464, 1731691312717584530953536064, -2648274890815417717783241504, 3377022759269984929358955904, -3360446151901210148680536800, 2057659314314475269763470928, 653739958976932356603243632, -4151680289253921297597916224, 7156105570314713375171635728, -8345598553754790948443289824, 7156105570314713375171635728, -4151680289253921297597916224, 653739958976932356603243632, 2057659314314475269763470928, -3360446151901210148680536800, 3377022759269984929358955904, -2648274890815417717783241504, 1731691312717584530953536064, -970239691344126771835490464, 471849496728797453327677952, -200228709971965847558266080, 74287447158763338654953928, -24036083750312160987557944, 6773904445545718217303840, -1648136006306391244361992, 348682264753216509527600, -62769108022916042992968, 10443515887600292065824, -1402761000709760431608, 247437294417096069096, -19797528580074000000, 6671521483326000000, 0, 174201750000000000] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 6) z / 9677875000000000 = _
  rw [coeff_33_38]

theorem Q_33_39 (z : ℝ) : Q z 33 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_33_40 : B557.pget B557.P_g3 5 7 = [-174201750000000000, 0, -6671521483326000000, 19797528580074000000, -247437294417096069096, 1402761000709760431608, -10443515887600292065824, 62769108022916042992968, -348682264753216509527600, 1648136006306391244361992, -6773904445545718217303840, 24036083750312160987557944, -74287447158763338654953928, 200228709971965847558266080, -471849496728797453327677952, 970239691344126771835490464, -1731691312717584530953536064, 2648274890815417717783241504, -3377022759269984929358955904, 3360446151901210148680536800, -2057659314314475269763470928, -653739958976932356603243632, 4151680289253921297597916224, -7156105570314713375171635728, 8345598553754790948443289824, -7156105570314713375171635728, 4151680289253921297597916224, -653739958976932356603243632, -2057659314314475269763470928, 3360446151901210148680536800, -3377022759269984929358955904, 2648274890815417717783241504, -1731691312717584530953536064, 970239691344126771835490464, -471849496728797453327677952, 200228709971965847558266080, -74287447158763338654953928, 24036083750312160987557944, -6773904445545718217303840, 1648136006306391244361992, -348682264753216509527600, 62769108022916042992968, -10443515887600292065824, 1402761000709760431608, -247437294417096069096, 19797528580074000000, -6671521483326000000, 0, -174201750000000000] := rfl

theorem Q_33_40 (z : ℝ) : Q z 33 40 = B557.pev [-174201750000000000, 0, -6671521483326000000, 19797528580074000000, -247437294417096069096, 1402761000709760431608, -10443515887600292065824, 62769108022916042992968, -348682264753216509527600, 1648136006306391244361992, -6773904445545718217303840, 24036083750312160987557944, -74287447158763338654953928, 200228709971965847558266080, -471849496728797453327677952, 970239691344126771835490464, -1731691312717584530953536064, 2648274890815417717783241504, -3377022759269984929358955904, 3360446151901210148680536800, -2057659314314475269763470928, -653739958976932356603243632, 4151680289253921297597916224, -7156105570314713375171635728, 8345598553754790948443289824, -7156105570314713375171635728, 4151680289253921297597916224, -653739958976932356603243632, -2057659314314475269763470928, 3360446151901210148680536800, -3377022759269984929358955904, 2648274890815417717783241504, -1731691312717584530953536064, 970239691344126771835490464, -471849496728797453327677952, 200228709971965847558266080, -74287447158763338654953928, 24036083750312160987557944, -6773904445545718217303840, 1648136006306391244361992, -348682264753216509527600, 62769108022916042992968, -10443515887600292065824, 1402761000709760431608, -247437294417096069096, 19797528580074000000, -6671521483326000000, 0, -174201750000000000] z / (9677875000000000 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_33, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g3 5 7) z / 9677875000000000 = _
  rw [coeff_33_40]

theorem Q_33_41 (z : ℝ) : Q z 33 41 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_42 (z : ℝ) : Q z 33 42 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_43 (z : ℝ) : Q z 33 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_44 (z : ℝ) : Q z 33 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_45 (z : ℝ) : Q z 33 45 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_46 (z : ℝ) : Q z 33 46 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_33_47 (z : ℝ) : Q z 33 47 = 0 := by
  rw [Q_sum]
  norm_num only [val48_33, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


end CPhysUnit557Rows08_09Clearing272
