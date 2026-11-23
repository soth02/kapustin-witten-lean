import CPhysUnit557Rows22_23ModeG5_274
import CPhysUnit557Rows22_23ModeG6_274

open KWCPhys363
open scoped Matrix BigOperators

namespace CPhysUnit557Rows22_23Clearing272

noncomputable def m1 : Mat48 := CPhysUnitLambda145.ModeM - 1

theorem m1_row_7 (j : Fin (24+24)) : m1 7 j = (if j = 32 then -1 else 0) + (if j = 46 then 1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_7]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m1_row_23 (j : Fin (24+24)) : m1 23 j = (if j = 32 then -1 else 0) + (if j = 46 then 1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_23]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m1_row_32 (j : Fin (24+24)) : m1 32 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_32]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m1_row_46 (j : Fin (24+24)) : m1 46 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_46]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m1_row_8 (j : Fin (24+24)) : m1 8 j = (if j = 31 then 1 else 0) + (if j = 47 then 1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_8]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m1_row_22 (j : Fin (24+24)) : m1 22 j = (if j = 31 then -1 else 0) + (if j = 47 then -1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_22]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m1_row_31 (j : Fin (24+24)) : m1 31 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_31]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m1_row_47 (j : Fin (24+24)) : m1 47 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) := by
  simp only [m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_47]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

noncomputable def lp1 : Mat48 := CPhysUnitLambda145.ModeM * m1

theorem lp1_row_22 (j : Fin (24+24)) : lp1 22 j = (if j = 8 then -2 else 0) + (if j = 22 then 2 else 0) + (if j = 31 then -1 else 0) + (if j = 47 then -1 else 0) := by
  simp only [lp1, Matrix.mul_apply, mode_row_22]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m1_row_22, m1_row_31, m1_row_47]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp1_row_46 (j : Fin (24+24)) : lp1 46 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) + (if j = 32 then -2 else 0) + (if j = 46 then 2 else 0) := by
  simp only [lp1, Matrix.mul_apply, mode_row_46]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m1_row_7, m1_row_23, m1_row_46]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp1_row_23 (j : Fin (24+24)) : lp1 23 j = (if j = 7 then 2 else 0) + (if j = 23 then 2 else 0) + (if j = 32 then -1 else 0) + (if j = 46 then 1 else 0) := by
  simp only [lp1, Matrix.mul_apply, mode_row_23]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m1_row_23, m1_row_32, m1_row_46]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp1_row_47 (j : Fin (24+24)) : lp1 47 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) + (if j = 31 then 2 else 0) + (if j = 47 then 2 else 0) := by
  simp only [lp1, Matrix.mul_apply, mode_row_47]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m1_row_8, m1_row_22, m1_row_47]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

noncomputable def m2 : Mat48 := CPhysUnitLambda145.ModeM - (2 : ℝ) • 1

theorem m2_row_7 (j : Fin (24+24)) : m2 7 j = (if j = 7 then -1 else 0) + (if j = 32 then -1 else 0) + (if j = 46 then 1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_7]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m2_row_23 (j : Fin (24+24)) : m2 23 j = (if j = 23 then -1 else 0) + (if j = 32 then -1 else 0) + (if j = 46 then 1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_23]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m2_row_32 (j : Fin (24+24)) : m2 32 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) + (if j = 32 then -1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_32]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m2_row_46 (j : Fin (24+24)) : m2 46 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) + (if j = 46 then -1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_46]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m2_row_8 (j : Fin (24+24)) : m2 8 j = (if j = 8 then -1 else 0) + (if j = 31 then 1 else 0) + (if j = 47 then 1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_8]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m2_row_22 (j : Fin (24+24)) : m2 22 j = (if j = 22 then -1 else 0) + (if j = 31 then -1 else 0) + (if j = 47 then -1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_22]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m2_row_31 (j : Fin (24+24)) : m2 31 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) + (if j = 31 then -1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_31]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m2_row_47 (j : Fin (24+24)) : m2 47 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) + (if j = 47 then -1 else 0) := by
  simp only [m2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_47]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

noncomputable def lp2 : Mat48 := lp1 * m2

theorem lp2_row_22 (j : Fin (24+24)) : lp2 22 j = (if j = 31 then -3 else 0) + (if j = 47 then -3 else 0) := by
  simp only [lp2, Matrix.mul_apply, lp1_row_22]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m2_row_8, m2_row_22, m2_row_31, m2_row_47]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp2_row_46 (j : Fin (24+24)) : lp2 46 j = (if j = 7 then 3 else 0) + (if j = 23 then 3 else 0) := by
  simp only [lp2, Matrix.mul_apply, lp1_row_46]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m2_row_7, m2_row_23, m2_row_32, m2_row_46]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp2_row_23 (j : Fin (24+24)) : lp2 23 j = (if j = 32 then -3 else 0) + (if j = 46 then 3 else 0) := by
  simp only [lp2, Matrix.mul_apply, lp1_row_23]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m2_row_7, m2_row_23, m2_row_32, m2_row_46]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp2_row_47 (j : Fin (24+24)) : lp2 47 j = (if j = 8 then 3 else 0) + (if j = 22 then -3 else 0) := by
  simp only [lp2, Matrix.mul_apply, lp1_row_47]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m2_row_8, m2_row_22, m2_row_31, m2_row_47]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

noncomputable def m3 : Mat48 := CPhysUnitLambda145.ModeM - (3 : ℝ) • 1

theorem m3_row_7 (j : Fin (24+24)) : m3 7 j = (if j = 7 then -2 else 0) + (if j = 32 then -1 else 0) + (if j = 46 then 1 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_7]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m3_row_23 (j : Fin (24+24)) : m3 23 j = (if j = 23 then -2 else 0) + (if j = 32 then -1 else 0) + (if j = 46 then 1 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_23]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m3_row_32 (j : Fin (24+24)) : m3 32 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) + (if j = 32 then -2 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_32]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m3_row_46 (j : Fin (24+24)) : m3 46 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) + (if j = 46 then -2 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_46]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m3_row_8 (j : Fin (24+24)) : m3 8 j = (if j = 8 then -2 else 0) + (if j = 31 then 1 else 0) + (if j = 47 then 1 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_8]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m3_row_22 (j : Fin (24+24)) : m3 22 j = (if j = 22 then -2 else 0) + (if j = 31 then -1 else 0) + (if j = 47 then -1 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_22]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m3_row_31 (j : Fin (24+24)) : m3 31 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) + (if j = 31 then -2 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_31]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem m3_row_47 (j : Fin (24+24)) : m3 47 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) + (if j = 47 then -2 else 0) := by
  simp only [m3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mode_row_47]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

noncomputable def lp3 : Mat48 := lp2 * m3

theorem lp3_row_22 (j : Fin (24+24)) : lp3 22 j = (if j = 8 then -6 else 0) + (if j = 22 then 6 else 0) + (if j = 31 then 6 else 0) + (if j = 47 then 6 else 0) := by
  simp only [lp3, Matrix.mul_apply, lp2_row_22]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m3_row_31, m3_row_47]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp3_row_46 (j : Fin (24+24)) : lp3 46 j = (if j = 7 then -6 else 0) + (if j = 23 then -6 else 0) + (if j = 32 then -6 else 0) + (if j = 46 then 6 else 0) := by
  simp only [lp3, Matrix.mul_apply, lp2_row_46]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m3_row_7, m3_row_23]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp3_row_23 (j : Fin (24+24)) : lp3 23 j = (if j = 7 then 6 else 0) + (if j = 23 then 6 else 0) + (if j = 32 then 6 else 0) + (if j = 46 then -6 else 0) := by
  simp only [lp3, Matrix.mul_apply, lp2_row_23]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m3_row_32, m3_row_46]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lp3_row_47 (j : Fin (24+24)) : lp3 47 j = (if j = 8 then -6 else 0) + (if j = 22 then 6 else 0) + (if j = 31 then 6 else 0) + (if j = 47 then 6 else 0) := by
  simp only [lp3, Matrix.mul_apply, lp2_row_47]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [m3_row_8, m3_row_22]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lambda_row_22 (j : Fin (24+24)) : Λ 22 j = (if j = 8 then (-1 / 2 : ℝ) else 0) + (if j = 22 then (3 / 2 : ℝ) else 0) + (if j = 31 then (-1 / 2 : ℝ) else 0) + (if j = 47 then (-1 / 2 : ℝ) else 0) := by
  change CPhysUnitLambda145.ModeM 22 j + (2 : ℝ) * ((1 / 24 : ℝ) * lp3 22 j) = _
  rw [mode_row_22, lp3_row_22]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem mode_square_row_22 (j : Fin (24+24)) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 22 j = (if j = 8 then -2 else 0) + (if j = 22 then 3 else 0) + (if j = 31 then -2 else 0) + (if j = 47 then -2 else 0) := by
  simp only [Matrix.mul_apply, mode_row_22]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mode_row_22, mode_row_31, mode_row_47]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lambda_row_46 (j : Fin (24+24)) : Λ 46 j = (if j = 7 then (1 / 2 : ℝ) else 0) + (if j = 23 then (1 / 2 : ℝ) else 0) + (if j = 32 then (-1 / 2 : ℝ) else 0) + (if j = 46 then (3 / 2 : ℝ) else 0) := by
  change CPhysUnitLambda145.ModeM 46 j + (2 : ℝ) * ((1 / 24 : ℝ) * lp3 46 j) = _
  rw [mode_row_46, lp3_row_46]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem mode_square_row_46 (j : Fin (24+24)) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 46 j = (if j = 7 then 2 else 0) + (if j = 23 then 2 else 0) + (if j = 32 then -2 else 0) + (if j = 46 then 3 else 0) := by
  simp only [Matrix.mul_apply, mode_row_46]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mode_row_7, mode_row_23, mode_row_46]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lambda_row_23 (j : Fin (24+24)) : Λ 23 j = (if j = 7 then (1 / 2 : ℝ) else 0) + (if j = 23 then (3 / 2 : ℝ) else 0) + (if j = 32 then (-1 / 2 : ℝ) else 0) + (if j = 46 then (1 / 2 : ℝ) else 0) := by
  change CPhysUnitLambda145.ModeM 23 j + (2 : ℝ) * ((1 / 24 : ℝ) * lp3 23 j) = _
  rw [mode_row_23, lp3_row_23]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem mode_square_row_23 (j : Fin (24+24)) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 23 j = (if j = 7 then 2 else 0) + (if j = 23 then 3 else 0) + (if j = 32 then -2 else 0) + (if j = 46 then 2 else 0) := by
  simp only [Matrix.mul_apply, mode_row_23]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mode_row_23, mode_row_32, mode_row_46]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem lambda_row_47 (j : Fin (24+24)) : Λ 47 j = (if j = 8 then (1 / 2 : ℝ) else 0) + (if j = 22 then (-1 / 2 : ℝ) else 0) + (if j = 31 then (1 / 2 : ℝ) else 0) + (if j = 47 then (3 / 2 : ℝ) else 0) := by
  change CPhysUnitLambda145.ModeM 47 j + (2 : ℝ) * ((1 / 24 : ℝ) * lp3 47 j) = _
  rw [mode_row_47, lp3_row_47]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

theorem mode_square_row_47 (j : Fin (24+24)) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 47 j = (if j = 8 then 2 else 0) + (if j = 22 then -2 else 0) + (if j = 31 then 2 else 0) + (if j = 47 then 3 else 0) := by
  simp only [Matrix.mul_apply, mode_row_47]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mode_row_8, mode_row_22, mode_row_47]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]

end CPhysUnit557Rows22_23Clearing272
