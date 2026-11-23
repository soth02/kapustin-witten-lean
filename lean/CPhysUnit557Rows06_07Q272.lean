import CPhysUnit557Rows06_07Data272

namespace CPhysUnit557Rows06_07Clearing272

theorem Q_sum (z : ℝ) (i j : Fin (24+24)) : Q z i j = (if i.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) ∧ j.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) then B557.pev (B557.pget B557.P_g0 (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf i.val) (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) ∧ j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pev (B557.pget B557.P_g1 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf i.val) (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) ∧ j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pev (B557.pget B557.P_g2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf i.val) (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) ∧ j.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) then B557.pev (B557.pget B557.P_g3 (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf i.val) (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([6, 45] : List ℕ) ∧ j.val ∈ ([6, 45] : List ℕ) then B557.pev (B557.pget B557.P_g4 (([6, 45] : List ℕ).idxOf i.val) (([6, 45] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([7, 23, 32, 46] : List ℕ) ∧ j.val ∈ ([7, 23, 32, 46] : List ℕ) then B557.pev (B557.pget B557.P_g5 (([7, 23, 32, 46] : List ℕ).idxOf i.val) (([7, 23, 32, 46] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([8, 22, 31, 47] : List ℕ) ∧ j.val ∈ ([8, 22, 31, 47] : List ℕ) then B557.pev (B557.pget B557.P_g6 (([8, 22, 31, 47] : List ℕ).idxOf i.val) (([8, 22, 31, 47] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([21, 30] : List ℕ) ∧ j.val ∈ ([21, 30] : List ℕ) then B557.pev (B557.pget B557.P_g7 (([21, 30] : List ℕ).idxOf i.val) (([21, 30] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) := by
  simp only [Q, sum8, add_assoc, add_zero]
  rfl

theorem Q_6_0 (z : ℝ) : Q z 6 0 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_1 (z : ℝ) : Q z 6 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_2 (z : ℝ) : Q z 6 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_3 (z : ℝ) : Q z 6 3 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_4 (z : ℝ) : Q z 6 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_5 (z : ℝ) : Q z 6 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_6_6 : B557.pget B557.P_g4 0 0 = [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] := rfl

theorem Q_6_6 (z : ℝ) : Q z 6 6 = B557.pev [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_6, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g4 0 0) z / 557 = _
  rw [coeff_6_6]

theorem Q_6_7 (z : ℝ) : Q z 6 7 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_8 (z : ℝ) : Q z 6 8 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_9 (z : ℝ) : Q z 6 9 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_10 (z : ℝ) : Q z 6 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_11 (z : ℝ) : Q z 6 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_12 (z : ℝ) : Q z 6 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_13 (z : ℝ) : Q z 6 13 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_14 (z : ℝ) : Q z 6 14 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_15 (z : ℝ) : Q z 6 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_16 (z : ℝ) : Q z 6 16 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_17 (z : ℝ) : Q z 6 17 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_18 (z : ℝ) : Q z 6 18 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_19 (z : ℝ) : Q z 6 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_20 (z : ℝ) : Q z 6 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_21 (z : ℝ) : Q z 6 21 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_22 (z : ℝ) : Q z 6 22 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_23 (z : ℝ) : Q z 6 23 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_24 (z : ℝ) : Q z 6 24 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_25 (z : ℝ) : Q z 6 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_26 (z : ℝ) : Q z 6 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_27 (z : ℝ) : Q z 6 27 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_28 (z : ℝ) : Q z 6 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_29 (z : ℝ) : Q z 6 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_30 (z : ℝ) : Q z 6 30 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_31 (z : ℝ) : Q z 6 31 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_32 (z : ℝ) : Q z 6 32 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_33 (z : ℝ) : Q z 6 33 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_34 (z : ℝ) : Q z 6 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_35 (z : ℝ) : Q z 6 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_36 (z : ℝ) : Q z 6 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_37 (z : ℝ) : Q z 6 37 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_38 (z : ℝ) : Q z 6 38 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_39 (z : ℝ) : Q z 6 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_40 (z : ℝ) : Q z 6 40 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_41 (z : ℝ) : Q z 6 41 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_42 (z : ℝ) : Q z 6 42 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_43 (z : ℝ) : Q z 6 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_44 (z : ℝ) : Q z 6 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_6_45 : B557.pget B557.P_g4 0 1 = [0, 0, 80064, 0, 1974912, 0, 22907200, 0, 166426368, 0, 850840128, 0, 3258978432, 0, 9719529408, 0, 23149384704, 0, 44795220864, 0, 71250234624, 0, 93861535872, 0, 102846228992, 0, 93861535872, 0, 71250234624, 0, 44795220864, 0, 23149384704, 0, 9719529408, 0, 3258978432, 0, 850840128, 0, 166426368, 0, 22907200, 0, 1974912, 0, 80064, 0, 0] := rfl

theorem Q_6_45 (z : ℝ) : Q z 6 45 = B557.pev [0, 0, 80064, 0, 1974912, 0, 22907200, 0, 166426368, 0, 850840128, 0, 3258978432, 0, 9719529408, 0, 23149384704, 0, 44795220864, 0, 71250234624, 0, 93861535872, 0, 102846228992, 0, 93861535872, 0, 71250234624, 0, 44795220864, 0, 23149384704, 0, 9719529408, 0, 3258978432, 0, 850840128, 0, 166426368, 0, 22907200, 0, 1974912, 0, 80064, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_6, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g4 0 1) z / 557 = _
  rw [coeff_6_45]

theorem Q_6_46 (z : ℝ) : Q z 6 46 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_6_47 (z : ℝ) : Q z 6 47 = 0 := by
  rw [Q_sum]
  norm_num only [val48_6, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_0 (z : ℝ) : Q z 30 0 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_1 (z : ℝ) : Q z 30 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_2 (z : ℝ) : Q z 30 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_3 (z : ℝ) : Q z 30 3 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_4 (z : ℝ) : Q z 30 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_5 (z : ℝ) : Q z 30 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_6 (z : ℝ) : Q z 30 6 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_7 (z : ℝ) : Q z 30 7 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_8 (z : ℝ) : Q z 30 8 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_9 (z : ℝ) : Q z 30 9 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_10 (z : ℝ) : Q z 30 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_11 (z : ℝ) : Q z 30 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_12 (z : ℝ) : Q z 30 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_13 (z : ℝ) : Q z 30 13 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_14 (z : ℝ) : Q z 30 14 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_15 (z : ℝ) : Q z 30 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_16 (z : ℝ) : Q z 30 16 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_17 (z : ℝ) : Q z 30 17 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_18 (z : ℝ) : Q z 30 18 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_19 (z : ℝ) : Q z 30 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_20 (z : ℝ) : Q z 30 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_30_21 : B557.pget B557.P_g7 1 0 = [0, 0, -80064, 0, -1974912, 0, -22907200, 0, -166426368, 0, -850840128, 0, -3258978432, 0, -9719529408, 0, -23149384704, 0, -44795220864, 0, -71250234624, 0, -93861535872, 0, -102846228992, 0, -93861535872, 0, -71250234624, 0, -44795220864, 0, -23149384704, 0, -9719529408, 0, -3258978432, 0, -850840128, 0, -166426368, 0, -22907200, 0, -1974912, 0, -80064, 0, 0] := rfl

theorem Q_30_21 (z : ℝ) : Q z 30 21 = B557.pev [0, 0, -80064, 0, -1974912, 0, -22907200, 0, -166426368, 0, -850840128, 0, -3258978432, 0, -9719529408, 0, -23149384704, 0, -44795220864, 0, -71250234624, 0, -93861535872, 0, -102846228992, 0, -93861535872, 0, -71250234624, 0, -44795220864, 0, -23149384704, 0, -9719529408, 0, -3258978432, 0, -850840128, 0, -166426368, 0, -22907200, 0, -1974912, 0, -80064, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_30, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g7 1 0) z / 557 = _
  rw [coeff_30_21]

theorem Q_30_22 (z : ℝ) : Q z 30 22 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_23 (z : ℝ) : Q z 30 23 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_24 (z : ℝ) : Q z 30 24 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_25 (z : ℝ) : Q z 30 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_26 (z : ℝ) : Q z 30 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_27 (z : ℝ) : Q z 30 27 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_28 (z : ℝ) : Q z 30 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_29 (z : ℝ) : Q z 30 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_30_30 : B557.pget B557.P_g7 1 1 = [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] := rfl

theorem Q_30_30 (z : ℝ) : Q z 30 30 = B557.pev [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_30, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g7 1 1) z / 557 = _
  rw [coeff_30_30]

theorem Q_30_31 (z : ℝ) : Q z 30 31 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_32 (z : ℝ) : Q z 30 32 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_33 (z : ℝ) : Q z 30 33 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_34 (z : ℝ) : Q z 30 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_35 (z : ℝ) : Q z 30 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_36 (z : ℝ) : Q z 30 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_37 (z : ℝ) : Q z 30 37 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_38 (z : ℝ) : Q z 30 38 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_39 (z : ℝ) : Q z 30 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_40 (z : ℝ) : Q z 30 40 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_41 (z : ℝ) : Q z 30 41 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_42 (z : ℝ) : Q z 30 42 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_43 (z : ℝ) : Q z 30 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_44 (z : ℝ) : Q z 30 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_45 (z : ℝ) : Q z 30 45 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_46 (z : ℝ) : Q z 30 46 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_30_47 (z : ℝ) : Q z 30 47 = 0 := by
  rw [Q_sum]
  norm_num only [val48_30, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_0 (z : ℝ) : Q z 7 0 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_1 (z : ℝ) : Q z 7 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_2 (z : ℝ) : Q z 7 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_3 (z : ℝ) : Q z 7 3 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_4 (z : ℝ) : Q z 7 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_5 (z : ℝ) : Q z 7 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_6 (z : ℝ) : Q z 7 6 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_7_7 : B557.pget B557.P_g5 0 0 = [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] := rfl

theorem Q_7_7 (z : ℝ) : Q z 7 7 = B557.pev [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_7, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 0 0) z / 557 = _
  rw [coeff_7_7]

theorem Q_7_8 (z : ℝ) : Q z 7 8 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_9 (z : ℝ) : Q z 7 9 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_10 (z : ℝ) : Q z 7 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_11 (z : ℝ) : Q z 7 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_12 (z : ℝ) : Q z 7 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_13 (z : ℝ) : Q z 7 13 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_14 (z : ℝ) : Q z 7 14 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_15 (z : ℝ) : Q z 7 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_16 (z : ℝ) : Q z 7 16 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_17 (z : ℝ) : Q z 7 17 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_18 (z : ℝ) : Q z 7 18 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_19 (z : ℝ) : Q z 7 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_20 (z : ℝ) : Q z 7 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_21 (z : ℝ) : Q z 7 21 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_22 (z : ℝ) : Q z 7 22 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_7_23 : B557.pget B557.P_g5 0 1 = [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] := rfl

theorem Q_7_23 (z : ℝ) : Q z 7 23 = B557.pev [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_7, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 0 1) z / 557 = _
  rw [coeff_7_23]

theorem Q_7_24 (z : ℝ) : Q z 7 24 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_25 (z : ℝ) : Q z 7 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_26 (z : ℝ) : Q z 7 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_27 (z : ℝ) : Q z 7 27 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_28 (z : ℝ) : Q z 7 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_29 (z : ℝ) : Q z 7 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_30 (z : ℝ) : Q z 7 30 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_31 (z : ℝ) : Q z 7 31 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_7_32 : B557.pget B557.P_g5 0 2 = [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] := rfl

theorem Q_7_32 (z : ℝ) : Q z 7 32 = B557.pev [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_7, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 0 2) z / 557 = _
  rw [coeff_7_32]

theorem Q_7_33 (z : ℝ) : Q z 7 33 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_34 (z : ℝ) : Q z 7 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_35 (z : ℝ) : Q z 7 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_36 (z : ℝ) : Q z 7 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_37 (z : ℝ) : Q z 7 37 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_38 (z : ℝ) : Q z 7 38 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_39 (z : ℝ) : Q z 7 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_40 (z : ℝ) : Q z 7 40 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_41 (z : ℝ) : Q z 7 41 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_42 (z : ℝ) : Q z 7 42 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_43 (z : ℝ) : Q z 7 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_44 (z : ℝ) : Q z 7 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_7_45 (z : ℝ) : Q z 7 45 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_7_46 : B557.pget B557.P_g5 0 3 = [0, 0, 60048, 0, 1481184, 0, 17180400, 0, 124819776, 0, 638130096, 0, 2444233824, 0, 7289647056, 0, 17362038528, 0, 33596415648, 0, 53437675968, 0, 70396151904, 0, 77134671744, 0, 70396151904, 0, 53437675968, 0, 33596415648, 0, 17362038528, 0, 7289647056, 0, 2444233824, 0, 638130096, 0, 124819776, 0, 17180400, 0, 1481184, 0, 60048, 0, 0] := rfl

theorem Q_7_46 (z : ℝ) : Q z 7 46 = B557.pev [0, 0, 60048, 0, 1481184, 0, 17180400, 0, 124819776, 0, 638130096, 0, 2444233824, 0, 7289647056, 0, 17362038528, 0, 33596415648, 0, 53437675968, 0, 70396151904, 0, 77134671744, 0, 70396151904, 0, 53437675968, 0, 33596415648, 0, 17362038528, 0, 7289647056, 0, 2444233824, 0, 638130096, 0, 124819776, 0, 17180400, 0, 1481184, 0, 60048, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_7, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g5 0 3) z / 557 = _
  rw [coeff_7_46]

theorem Q_7_47 (z : ℝ) : Q z 7 47 = 0 := by
  rw [Q_sum]
  norm_num only [val48_7, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_0 (z : ℝ) : Q z 31 0 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_0, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_1 (z : ℝ) : Q z 31 1 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_1, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_2 (z : ℝ) : Q z 31 2 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_2, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_3 (z : ℝ) : Q z 31 3 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_3, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_4 (z : ℝ) : Q z 31 4 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_4, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_5 (z : ℝ) : Q z 31 5 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_5, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_6 (z : ℝ) : Q z 31 6 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_6, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_7 (z : ℝ) : Q z 31 7 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_7, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_31_8 : B557.pget B557.P_g6 2 0 = [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] := rfl

theorem Q_31_8 (z : ℝ) : Q z 31 8 = B557.pev [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_31, val48_8, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 2 0) z / 557 = _
  rw [coeff_31_8]

theorem Q_31_9 (z : ℝ) : Q z 31 9 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_9, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_10 (z : ℝ) : Q z 31 10 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_10, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_11 (z : ℝ) : Q z 31 11 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_11, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_12 (z : ℝ) : Q z 31 12 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_12, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_13 (z : ℝ) : Q z 31 13 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_13, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_14 (z : ℝ) : Q z 31 14 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_14, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_15 (z : ℝ) : Q z 31 15 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_15, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_16 (z : ℝ) : Q z 31 16 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_16, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_17 (z : ℝ) : Q z 31 17 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_17, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_18 (z : ℝ) : Q z 31 18 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_18, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_19 (z : ℝ) : Q z 31 19 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_19, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_20 (z : ℝ) : Q z 31 20 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_20, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_21 (z : ℝ) : Q z 31 21 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_21, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_31_22 : B557.pget B557.P_g6 2 1 = [0, 0, -60048, 0, -1481184, 0, -17180400, 0, -124819776, 0, -638130096, 0, -2444233824, 0, -7289647056, 0, -17362038528, 0, -33596415648, 0, -53437675968, 0, -70396151904, 0, -77134671744, 0, -70396151904, 0, -53437675968, 0, -33596415648, 0, -17362038528, 0, -7289647056, 0, -2444233824, 0, -638130096, 0, -124819776, 0, -17180400, 0, -1481184, 0, -60048, 0, 0] := rfl

theorem Q_31_22 (z : ℝ) : Q z 31 22 = B557.pev [0, 0, -60048, 0, -1481184, 0, -17180400, 0, -124819776, 0, -638130096, 0, -2444233824, 0, -7289647056, 0, -17362038528, 0, -33596415648, 0, -53437675968, 0, -70396151904, 0, -77134671744, 0, -70396151904, 0, -53437675968, 0, -33596415648, 0, -17362038528, 0, -7289647056, 0, -2444233824, 0, -638130096, 0, -124819776, 0, -17180400, 0, -1481184, 0, -60048, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_31, val48_22, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 2 1) z / 557 = _
  rw [coeff_31_22]

theorem Q_31_23 (z : ℝ) : Q z 31 23 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_23, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_24 (z : ℝ) : Q z 31 24 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_24, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_25 (z : ℝ) : Q z 31 25 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_25, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_26 (z : ℝ) : Q z 31 26 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_26, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_27 (z : ℝ) : Q z 31 27 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_27, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_28 (z : ℝ) : Q z 31 28 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_28, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_29 (z : ℝ) : Q z 31 29 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_29, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_30 (z : ℝ) : Q z 31 30 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_30, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_31_31 : B557.pget B557.P_g6 2 2 = [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] := rfl

theorem Q_31_31 (z : ℝ) : Q z 31 31 = B557.pev [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_31, val48_31, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 2 2) z / 557 = _
  rw [coeff_31_31]

theorem Q_31_32 (z : ℝ) : Q z 31 32 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_32, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_33 (z : ℝ) : Q z 31 33 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_33, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_34 (z : ℝ) : Q z 31 34 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_34, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_35 (z : ℝ) : Q z 31 35 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_35, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_36 (z : ℝ) : Q z 31 36 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_36, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_37 (z : ℝ) : Q z 31 37 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_37, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_38 (z : ℝ) : Q z 31 38 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_38, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_39 (z : ℝ) : Q z 31 39 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_39, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_40 (z : ℝ) : Q z 31 40 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_40, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_41 (z : ℝ) : Q z 31 41 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_41, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_42 (z : ℝ) : Q z 31 42 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_42, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_43 (z : ℝ) : Q z 31 43 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_43, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_44 (z : ℝ) : Q z 31 44 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_44, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_45 (z : ℝ) : Q z 31 45 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_45, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem Q_31_46 (z : ℝ) : Q z 31 46 = 0 := by
  rw [Q_sum]
  norm_num only [val48_31, val48_46, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]


theorem coeff_31_47 : B557.pget B557.P_g6 2 3 = [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] := rfl

theorem Q_31_47 (z : ℝ) : Q z 31 47 = B557.pev [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] z / (557 : ℝ) := by
  rw [Q_sum]
  norm_num only [val48_31, val48_47, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and, if_true, if_false, zero_add, add_zero]
  change B557.pev (B557.pget B557.P_g6 2 3) z / 557 = _
  rw [coeff_31_47]

end CPhysUnit557Rows06_07Clearing272
