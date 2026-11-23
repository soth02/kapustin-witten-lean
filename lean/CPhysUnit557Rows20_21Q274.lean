import CPhysUnit557Rows20_21Data274

namespace CPhysUnit557Rows20_21Clearing272

theorem Q_sum (z : ℝ) (i j : Fin (24+24)) : Q z i j = (if i.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) ∧ j.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) then B557.pev (B557.pget B557.P_g0 (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf i.val) (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) ∧ j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pev (B557.pget B557.P_g1 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf i.val) (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) ∧ j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pev (B557.pget B557.P_g2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf i.val) (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) ∧ j.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) then B557.pev (B557.pget B557.P_g3 (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf i.val) (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([6, 45] : List ℕ) ∧ j.val ∈ ([6, 45] : List ℕ) then B557.pev (B557.pget B557.P_g4 (([6, 45] : List ℕ).idxOf i.val) (([6, 45] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([7, 23, 32, 46] : List ℕ) ∧ j.val ∈ ([7, 23, 32, 46] : List ℕ) then B557.pev (B557.pget B557.P_g5 (([7, 23, 32, 46] : List ℕ).idxOf i.val) (([7, 23, 32, 46] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([8, 22, 31, 47] : List ℕ) ∧ j.val ∈ ([8, 22, 31, 47] : List ℕ) then B557.pev (B557.pget B557.P_g6 (([8, 22, 31, 47] : List ℕ).idxOf i.val) (([8, 22, 31, 47] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([21, 30] : List ℕ) ∧ j.val ∈ ([21, 30] : List ℕ) then B557.pev (B557.pget B557.P_g7 (([21, 30] : List ℕ).idxOf i.val) (([21, 30] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) := by
  simp only [Q, sum8, add_assoc, add_zero]
  rfl

theorem Q_row_21 (z : ℝ) (j : Fin (24 + 24)) :
    Q z 21 j =
      (if j = 21 then B557.pev [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] z / (557 : ℝ) else 0) +
      (if j = 30 then B557.pev [0, 0, -80064, 0, -1974912, 0, -22907200, 0, -166426368, 0, -850840128, 0, -3258978432, 0, -9719529408, 0, -23149384704, 0, -44795220864, 0, -71250234624, 0, -93861535872, 0, -102846228992, 0, -93861535872, 0, -71250234624, 0, -44795220864, 0, -23149384704, 0, -9719529408, 0, -3258978432, 0, -850840128, 0, -166426368, 0, -22907200, 0, -1974912, 0, -80064, 0, 0] z / (557 : ℝ) else 0) := by
  rw [Q_sum]
  fin_cases j <;>
    norm_num only [val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, Fin.ext_iff, List.mem_cons, List.not_mem_nil,
      or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and,
      if_true, if_false, zero_add, add_zero] <;>
    rfl

theorem Q_row_45 (z : ℝ) (j : Fin (24 + 24)) :
    Q z 45 j =
      (if j = 6 then B557.pev [0, 0, 80064, 0, 1974912, 0, 22907200, 0, 166426368, 0, 850840128, 0, 3258978432, 0, 9719529408, 0, 23149384704, 0, 44795220864, 0, 71250234624, 0, 93861535872, 0, 102846228992, 0, 93861535872, 0, 71250234624, 0, 44795220864, 0, 23149384704, 0, 9719529408, 0, 3258978432, 0, 850840128, 0, 166426368, 0, 22907200, 0, 1974912, 0, 80064, 0, 0] z / (557 : ℝ) else 0) +
      (if j = 45 then B557.pev [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] z / (557 : ℝ) else 0) := by
  rw [Q_sum]
  fin_cases j <;>
    norm_num only [val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, Fin.ext_iff, List.mem_cons, List.not_mem_nil,
      or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and,
      if_true, if_false, zero_add, add_zero] <;>
    rfl

theorem Q_row_20_ext (z : ℝ) (j : Fin (24 + 24))
    (hj : j.val ∉ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ)) :
    Q z 20 j = 0 := by
  rw [Q_sum]
  fin_cases j <;>
    revert hj <;>
    norm_num only [val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, List.mem_cons, List.not_mem_nil,
      or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and,
      if_true, if_false, zero_add, add_zero, not_true_eq_false, not_false_eq_true, imp_self,
      false_imp_iff, implies_true]

theorem Q_row_44_ext (z : ℝ) (j : Fin (24 + 24))
    (hj : j.val ∉ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ)) :
    Q z 44 j = 0 := by
  rw [Q_sum]
  fin_cases j <;>
    revert hj <;>
    norm_num only [val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, List.mem_cons, List.not_mem_nil,
      or_false, or_true, false_or, true_or, and_self, and_false, and_true, false_and, true_and,
      if_true, if_false, zero_add, add_zero, not_true_eq_false, not_false_eq_true, imp_self,
      false_imp_iff, implies_true]

end CPhysUnit557Rows20_21Clearing272
