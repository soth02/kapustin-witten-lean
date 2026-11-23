import Dense20Data967
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense20967
open CPhysUnit557Rows20_21Clearing272
theorem v48_0 : (0:Fin 48).val = 0 := rfl
theorem v48_1 : (1:Fin 48).val = 1 := rfl
theorem v48_2 : (2:Fin 48).val = 2 := rfl
theorem v48_3 : (3:Fin 48).val = 3 := rfl
theorem v48_4 : (4:Fin 48).val = 4 := rfl
theorem v48_5 : (5:Fin 48).val = 5 := rfl
theorem v48_6 : (6:Fin 48).val = 6 := rfl
theorem v48_7 : (7:Fin 48).val = 7 := rfl
theorem v48_8 : (8:Fin 48).val = 8 := rfl
theorem v48_9 : (9:Fin 48).val = 9 := rfl
theorem v48_10 : (10:Fin 48).val = 10 := rfl
theorem v48_11 : (11:Fin 48).val = 11 := rfl
theorem v48_12 : (12:Fin 48).val = 12 := rfl
theorem v48_13 : (13:Fin 48).val = 13 := rfl
theorem v48_14 : (14:Fin 48).val = 14 := rfl
theorem v48_15 : (15:Fin 48).val = 15 := rfl
theorem v48_16 : (16:Fin 48).val = 16 := rfl
theorem v48_17 : (17:Fin 48).val = 17 := rfl
theorem v48_18 : (18:Fin 48).val = 18 := rfl
theorem v48_19 : (19:Fin 48).val = 19 := rfl
theorem v48_20 : (20:Fin 48).val = 20 := rfl
theorem v48_21 : (21:Fin 48).val = 21 := rfl
theorem v48_22 : (22:Fin 48).val = 22 := rfl
theorem v48_23 : (23:Fin 48).val = 23 := rfl
theorem v48_24 : (24:Fin 48).val = 24 := rfl
theorem v48_25 : (25:Fin 48).val = 25 := rfl
theorem v48_26 : (26:Fin 48).val = 26 := rfl
theorem v48_27 : (27:Fin 48).val = 27 := rfl
theorem v48_28 : (28:Fin 48).val = 28 := rfl
theorem v48_29 : (29:Fin 48).val = 29 := rfl
theorem v48_30 : (30:Fin 48).val = 30 := rfl
theorem v48_31 : (31:Fin 48).val = 31 := rfl
theorem v48_32 : (32:Fin 48).val = 32 := rfl
theorem v48_33 : (33:Fin 48).val = 33 := rfl
theorem v48_34 : (34:Fin 48).val = 34 := rfl
theorem v48_35 : (35:Fin 48).val = 35 := rfl
theorem v48_36 : (36:Fin 48).val = 36 := rfl
theorem v48_37 : (37:Fin 48).val = 37 := rfl
theorem v48_38 : (38:Fin 48).val = 38 := rfl
theorem v48_39 : (39:Fin 48).val = 39 := rfl
theorem v48_40 : (40:Fin 48).val = 40 := rfl
theorem v48_41 : (41:Fin 48).val = 41 := rfl
theorem v48_42 : (42:Fin 48).val = 42 := rfl
theorem v48_43 : (43:Fin 48).val = 43 := rfl
theorem v48_44 : (44:Fin 48).val = 44 := rfl
theorem v48_45 : (45:Fin 48).val = 45 := rfl
theorem v48_46 : (46:Fin 48).val = 46 := rfl
theorem v48_47 : (47:Fin 48).val = 47 := rfl

theorem G10 (j : Fin 24) : G 10 j = (if j = 11 then -1 else 0) + (if j = 19 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem GG10 (j : Fin 24) : (G*G) 10 j = (if j = 10 then -2 else 0) + (if j = 20 then 2 else 0) := by
  simp only [Matrix.mul_apply, G10]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_11, G_row_19]
  fin_cases j <;> norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem GG20 (j : Fin 24) : (G*G) 20 j = (if j = 10 then 2 else 0) + (if j = 20 then -2 else 0) := GG_row_20 j

theorem GGG20 (j : Fin 24) : ((G*G)*G) 20 j = (if j = 11 then -4 else 0) + (if j = 19 then -4 else 0) := by
  change (GG * G) 20 j = _
  simp only [Matrix.mul_apply, GG_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G10, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem GGGG20 (j : Fin 24) : ((G*G)*(G*G)) 20 j = (if j = 10 then -8 else 0) + (if j = 20 then 8 else 0) := by
  change (GG * (G*G)) 20 j = _
  rw [Matrix.mul_apply]
  simp only [GG_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [GG10, GG20]
  fin_cases j <;> norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

set_option maxHeartbeats 800000 in
theorem lambda_row20 (j : Fin 48) : Λ 20 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (3 / 2 : ℝ) else 0) + (if j = 35 then (1 / 2 : ℝ) else 0) + (if j = 43 then (1 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) with
  | left c =>
    change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [GG20, G_row_20, GGG20, GGGG20]
    fin_cases c <;> norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
  | right c =>
    change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [GG20, G_row_20, GGG20, GGGG20]
    fin_cases c <;> norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

set_option maxHeartbeats 800000 in
theorem lambda_row44 (j : Fin 48) : Λ 44 j = (if j = 11 then (-1 / 2 : ℝ) else 0) + (if j = 19 then (-1 / 2 : ℝ) else 0) + (if j = 34 then (-1 / 2 : ℝ) else 0) + (if j = 44 then (3 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) with
  | left c =>
    change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [GG20, G_row_20, GGG20, GGGG20]
    fin_cases c <;> norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
  | right c =>
    change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [GG20, G_row_20, GGG20, GGGG20]
    fin_cases c <;> norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

end Dense20967
