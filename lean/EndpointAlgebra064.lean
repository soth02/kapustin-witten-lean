/-
Packet 064, lane A -- endpoint algebra of the literal boundary matrix at the pole (h,s) = (1,0).

Every `T1055` coefficient has denominators in powers of `h` ONLY, so `T1055 1 0` is the literal
substitution h := 1, s := 0 and is perfectly regular at the pole.  At (1,0) every coefficient
except the bare `h` / `-h` ones vanishes; row 0 collapses to `-(x 0) - x 45`.

The 48 row lemmas below show that this literal endpoint action annihilates the accepted
zero-frequency sector `project054 0 x` for EVERY x, using only the accepted `rfl` row lemmas
(`Rows057`) and the accepted kernel-checked slot facts (`MatrixData062`).

The combined endpoint expression `quad055 (T1055 1 0) x + sum_k beta053 k 1 * |P_k x|^2` is then
zero for every P0-fixed x: the boundary matrix term dies by the row lemmas, the k = 0 Picone
summand dies because `beta053 0 1 = 0`, and the k = 1, 2 summands die because `P1 P0 = P2 P0 = 0`
(`ProjectorAlgebra054`).

Lane A's own exact rational recheck of the literal rows is
`agents/a/computation/{check064a.py, endpoint064a.json}`: all 48 rows annihilate the P0 image,
the total is 0 on the nonzero P0-fixed pole vector (slots 0 = 1, 45 = -1) and -2 on e_0, which is
not P0-fixed.  So `hP0` is a discriminating premise, not a decoration.
-/
import Coordinates062
import ProjectorAlgebra054

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace KWEndpoint064

open KWDensity055 KWDensity057 KWProjector054 KWPicone053 KWMatrix062

/-! ### 1. The 48 literal endpoint rows -/

theorem endpoint_row064_0 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 0 = 0 := by
  rw [t1_row057_0]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_4, paired054_8, paired054_10, partner054_10, sgn054_10, paired054_14, partner054_14, sgn054_14, paired054_18, paired054_39, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_1 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 1 = 0 := by
  rw [t1_row057_1]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_3, paired054_9, partner054_9, sgn054_9, paired054_17, paired054_19, paired054_23, partner054_23, sgn054_23, paired054_40, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_2 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 2 = 0 := by
  rw [t1_row057_2]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_6, paired054_12, partner054_12, sgn054_12, paired054_16, paired054_20, paired054_22, partner054_22, sgn054_22, paired054_41, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_3 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 3 = 0 := by
  rw [t1_row057_3]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_9, partner054_9, sgn054_9, paired054_17, paired054_19, paired054_23, partner054_23, sgn054_23, paired054_30, paired054_36, partner054_36, sgn054_36, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_4 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 4 = 0 := by
  rw [t1_row057_4]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_8, paired054_10, partner054_10, sgn054_10, paired054_14, partner054_14, sgn054_14, paired054_18, paired054_31, paired054_37, partner054_37, sgn054_37, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_5 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 5 = 0 := by
  rw [t1_row057_5]
  simp only [project054_zero, paired054_7, paired054_11, partner054_11, sgn054_11, paired054_13, partner054_13, sgn054_13, paired054_15, paired054_21, partner054_21, sgn054_21, paired054_32, paired054_38, partner054_38, sgn054_38, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_6 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 6 = 0 := by
  rw [t1_row057_6]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_12, partner054_12, sgn054_12, paired054_16, paired054_20, paired054_22, partner054_22, sgn054_22, paired054_27, paired054_33, partner054_33, sgn054_33, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_7 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 7 = 0 := by
  rw [t1_row057_7]
  simp only [project054_zero, paired054_5, paired054_11, partner054_11, sgn054_11, paired054_13, partner054_13, sgn054_13, paired054_15, paired054_21, partner054_21, sgn054_21, paired054_28, paired054_34, partner054_34, sgn054_34, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_8 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 8 = 0 := by
  rw [t1_row057_8]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_4, paired054_10, partner054_10, sgn054_10, paired054_14, partner054_14, sgn054_14, paired054_18, paired054_29, paired054_35, partner054_35, sgn054_35, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_9 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 9 = 0 := by
  rw [t1_row057_9]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_3, paired054_9, partner054_9, sgn054_9, paired054_17, paired054_19, paired054_23, partner054_23, sgn054_23, paired054_30, paired054_36, partner054_36, sgn054_36, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_10 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 10 = 0 := by
  rw [t1_row057_10]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_4, paired054_8, paired054_10, partner054_10, sgn054_10, paired054_14, partner054_14, sgn054_14, paired054_18, paired054_31, paired054_37, partner054_37, sgn054_37, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_11 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 11 = 0 := by
  rw [t1_row057_11]
  simp only [project054_zero, paired054_5, paired054_7, paired054_11, partner054_11, sgn054_11, paired054_13, partner054_13, sgn054_13, paired054_15, paired054_21, partner054_21, sgn054_21, paired054_32, paired054_38, partner054_38, sgn054_38, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_12 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 12 = 0 := by
  rw [t1_row057_12]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_6, paired054_12, partner054_12, sgn054_12, paired054_16, paired054_20, paired054_22, partner054_22, sgn054_22, paired054_27, paired054_33, partner054_33, sgn054_33, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_13 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 13 = 0 := by
  rw [t1_row057_13]
  simp only [project054_zero, paired054_5, paired054_7, paired054_11, partner054_11, sgn054_11, paired054_13, partner054_13, sgn054_13, paired054_15, paired054_21, partner054_21, sgn054_21, paired054_28, paired054_34, partner054_34, sgn054_34, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_14 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 14 = 0 := by
  rw [t1_row057_14]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_4, paired054_8, paired054_10, partner054_10, sgn054_10, paired054_14, partner054_14, sgn054_14, paired054_18, paired054_29, paired054_35, partner054_35, sgn054_35, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_15 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 15 = 0 := by
  rw [t1_row057_15]
  simp only [project054_zero, paired054_5, paired054_7, paired054_11, partner054_11, sgn054_11, paired054_13, partner054_13, sgn054_13, paired054_21, partner054_21, sgn054_21, paired054_24, partner054_24, sgn054_24, paired054_42, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_16 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 16 = 0 := by
  rw [t1_row057_16]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_6, paired054_12, partner054_12, sgn054_12, paired054_20, paired054_22, partner054_22, sgn054_22, paired054_25, partner054_25, sgn054_25, paired054_43, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_17 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 17 = 0 := by
  rw [t1_row057_17]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_3, paired054_9, partner054_9, sgn054_9, paired054_19, paired054_23, partner054_23, sgn054_23, paired054_26, partner054_26, sgn054_26, paired054_44, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_18 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 18 = 0 := by
  rw [t1_row057_18]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_4, paired054_8, paired054_10, partner054_10, sgn054_10, paired054_14, partner054_14, sgn054_14, paired054_39, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_19 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 19 = 0 := by
  rw [t1_row057_19]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_3, paired054_9, partner054_9, sgn054_9, paired054_17, paired054_23, partner054_23, sgn054_23, paired054_40, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_20 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 20 = 0 := by
  rw [t1_row057_20]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_6, paired054_12, partner054_12, sgn054_12, paired054_16, paired054_22, partner054_22, sgn054_22, paired054_41, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_21 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 21 = 0 := by
  rw [t1_row057_21]
  simp only [project054_zero, paired054_5, paired054_7, paired054_11, partner054_11, sgn054_11, paired054_13, partner054_13, sgn054_13, paired054_15, paired054_21, partner054_21, sgn054_21, paired054_24, partner054_24, sgn054_24, paired054_42, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_22 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 22 = 0 := by
  rw [t1_row057_22]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_6, paired054_12, partner054_12, sgn054_12, paired054_16, paired054_20, paired054_22, partner054_22, sgn054_22, paired054_25, partner054_25, sgn054_25, paired054_43, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_23 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 23 = 0 := by
  rw [t1_row057_23]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_3, paired054_9, partner054_9, sgn054_9, paired054_17, paired054_19, paired054_23, partner054_23, sgn054_23, paired054_26, partner054_26, sgn054_26, paired054_44, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_24 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 24 = 0 := by
  rw [t1_row057_24]
  simp only [project054_zero, paired054_15, paired054_21, partner054_21, sgn054_21, paired054_24, partner054_24, sgn054_24, paired054_28, paired054_32, paired054_34, partner054_34, sgn054_34, paired054_38, partner054_38, sgn054_38, paired054_42, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_25 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 25 = 0 := by
  rw [t1_row057_25]
  simp only [project054_zero, paired054_16, paired054_22, partner054_22, sgn054_22, paired054_25, partner054_25, sgn054_25, paired054_27, paired054_33, partner054_33, sgn054_33, paired054_41, paired054_43, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_26 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 26 = 0 := by
  rw [t1_row057_26]
  simp only [project054_zero, paired054_17, paired054_23, partner054_23, sgn054_23, paired054_26, partner054_26, sgn054_26, paired054_30, paired054_36, partner054_36, sgn054_36, paired054_40, paired054_44, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_27 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 27 = 0 := by
  rw [t1_row057_27]
  simp only [project054_zero, paired054_6, paired054_12, partner054_12, sgn054_12, paired054_25, partner054_25, sgn054_25, paired054_33, partner054_33, sgn054_33, paired054_41, paired054_43, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_28 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 28 = 0 := by
  rw [t1_row057_28]
  simp only [project054_zero, paired054_7, paired054_13, partner054_13, sgn054_13, paired054_24, partner054_24, sgn054_24, paired054_32, paired054_34, partner054_34, sgn054_34, paired054_38, partner054_38, sgn054_38, paired054_42, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_29 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 29 = 0 := by
  rw [t1_row057_29]
  simp only [project054_zero, paired054_8, paired054_14, partner054_14, sgn054_14, paired054_31, paired054_35, partner054_35, sgn054_35, paired054_37, partner054_37, sgn054_37, paired054_39, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_30 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 30 = 0 := by
  rw [t1_row057_30]
  simp only [project054_zero, paired054_3, paired054_9, partner054_9, sgn054_9, paired054_26, partner054_26, sgn054_26, paired054_36, partner054_36, sgn054_36, paired054_40, paired054_44, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_31 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 31 = 0 := by
  rw [t1_row057_31]
  simp only [project054_zero, paired054_4, paired054_10, partner054_10, sgn054_10, paired054_29, paired054_35, partner054_35, sgn054_35, paired054_37, partner054_37, sgn054_37, paired054_39, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_32 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 32 = 0 := by
  rw [t1_row057_32]
  simp only [project054_zero, paired054_5, paired054_11, partner054_11, sgn054_11, paired054_24, partner054_24, sgn054_24, paired054_28, paired054_34, partner054_34, sgn054_34, paired054_38, partner054_38, sgn054_38, paired054_42, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_33 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 33 = 0 := by
  rw [t1_row057_33]
  simp only [project054_zero, paired054_6, paired054_12, partner054_12, sgn054_12, paired054_25, partner054_25, sgn054_25, paired054_27, paired054_33, partner054_33, sgn054_33, paired054_41, paired054_43, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_34 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 34 = 0 := by
  rw [t1_row057_34]
  simp only [project054_zero, paired054_7, paired054_13, partner054_13, sgn054_13, paired054_24, partner054_24, sgn054_24, paired054_28, paired054_32, paired054_34, partner054_34, sgn054_34, paired054_38, partner054_38, sgn054_38, paired054_42, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_35 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 35 = 0 := by
  rw [t1_row057_35]
  simp only [project054_zero, paired054_8, paired054_14, partner054_14, sgn054_14, paired054_29, paired054_31, paired054_35, partner054_35, sgn054_35, paired054_37, partner054_37, sgn054_37, paired054_39, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_36 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 36 = 0 := by
  rw [t1_row057_36]
  simp only [project054_zero, paired054_3, paired054_9, partner054_9, sgn054_9, paired054_26, partner054_26, sgn054_26, paired054_30, paired054_36, partner054_36, sgn054_36, paired054_40, paired054_44, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_37 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 37 = 0 := by
  rw [t1_row057_37]
  simp only [project054_zero, paired054_4, paired054_10, partner054_10, sgn054_10, paired054_29, paired054_31, paired054_35, partner054_35, sgn054_35, paired054_37, partner054_37, sgn054_37, paired054_39, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_38 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 38 = 0 := by
  rw [t1_row057_38]
  simp only [project054_zero, paired054_5, paired054_11, partner054_11, sgn054_11, paired054_24, partner054_24, sgn054_24, paired054_28, paired054_32, paired054_34, partner054_34, sgn054_34, paired054_38, partner054_38, sgn054_38, paired054_42, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_39 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 39 = 0 := by
  rw [t1_row057_39]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_18, paired054_29, paired054_31, paired054_35, partner054_35, sgn054_35, paired054_37, partner054_37, sgn054_37, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_40 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 40 = 0 := by
  rw [t1_row057_40]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_19, paired054_26, partner054_26, sgn054_26, paired054_30, paired054_36, partner054_36, sgn054_36, paired054_44, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_41 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 41 = 0 := by
  rw [t1_row057_41]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_20, paired054_25, partner054_25, sgn054_25, paired054_27, paired054_33, partner054_33, sgn054_33, paired054_43, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_42 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 42 = 0 := by
  rw [t1_row057_42]
  simp only [project054_zero, paired054_15, paired054_21, partner054_21, sgn054_21, paired054_24, partner054_24, sgn054_24, paired054_28, paired054_32, paired054_34, partner054_34, sgn054_34, paired054_38, partner054_38, sgn054_38, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_43 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 43 = 0 := by
  rw [t1_row057_43]
  simp only [project054_zero, paired054_16, paired054_22, partner054_22, sgn054_22, paired054_25, partner054_25, sgn054_25, paired054_27, paired054_33, partner054_33, sgn054_33, paired054_41, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_44 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 44 = 0 := by
  rw [t1_row057_44]
  simp only [project054_zero, paired054_17, paired054_23, partner054_23, sgn054_23, paired054_26, partner054_26, sgn054_26, paired054_30, paired054_36, partner054_36, sgn054_36, paired054_40, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_45 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 45 = 0 := by
  rw [t1_row057_45]
  simp only [project054_zero, paired054_0, partner054_0, sgn054_0, paired054_18, paired054_29, paired054_31, paired054_35, partner054_35, sgn054_35, paired054_37, partner054_37, sgn054_37, paired054_39, paired054_45, partner054_45, sgn054_45, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_46 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 46 = 0 := by
  rw [t1_row057_46]
  simp only [project054_zero, paired054_1, partner054_1, sgn054_1, paired054_19, paired054_26, partner054_26, sgn054_26, paired054_30, paired054_36, partner054_36, sgn054_36, paired054_40, paired054_44, paired054_46, partner054_46, sgn054_46, Bool.false_eq_true, if_true, if_false]
  ring

theorem endpoint_row064_47 (x : Fin 48 → ℝ) : T1055 1 0 (project054 0 x) 47 = 0 := by
  rw [t1_row057_47]
  simp only [project054_zero, paired054_2, partner054_2, sgn054_2, paired054_20, paired054_25, partner054_25, sgn054_25, paired054_27, paired054_33, partner054_33, sgn054_33, paired054_41, paired054_43, paired054_47, partner054_47, sgn054_47, Bool.false_eq_true, if_true, if_false]
  ring

/-! ### 2. The endpoint action kills the zero-frequency sector -/

/-- Every literal row of the boundary matrix annihilates the k=0 sector at the pole. -/
theorem T1055_pole_project054_zero (x : Fin 48 → ℝ) :
    KWDensity055.T1055 1 0 (KWProjector054.project054 0 x) = 0 := by
  funext i
  show T1055 1 0 (project054 0 x) i = 0
  exact fin48_forall062 (P := fun i => T1055 1 0 (project054 0 x) i = 0)
    (endpoint_row064_0 x)
    (endpoint_row064_1 x)
    (endpoint_row064_2 x)
    (endpoint_row064_3 x)
    (endpoint_row064_4 x)
    (endpoint_row064_5 x)
    (endpoint_row064_6 x)
    (endpoint_row064_7 x)
    (endpoint_row064_8 x)
    (endpoint_row064_9 x)
    (endpoint_row064_10 x)
    (endpoint_row064_11 x)
    (endpoint_row064_12 x)
    (endpoint_row064_13 x)
    (endpoint_row064_14 x)
    (endpoint_row064_15 x)
    (endpoint_row064_16 x)
    (endpoint_row064_17 x)
    (endpoint_row064_18 x)
    (endpoint_row064_19 x)
    (endpoint_row064_20 x)
    (endpoint_row064_21 x)
    (endpoint_row064_22 x)
    (endpoint_row064_23 x)
    (endpoint_row064_24 x)
    (endpoint_row064_25 x)
    (endpoint_row064_26 x)
    (endpoint_row064_27 x)
    (endpoint_row064_28 x)
    (endpoint_row064_29 x)
    (endpoint_row064_30 x)
    (endpoint_row064_31 x)
    (endpoint_row064_32 x)
    (endpoint_row064_33 x)
    (endpoint_row064_34 x)
    (endpoint_row064_35 x)
    (endpoint_row064_36 x)
    (endpoint_row064_37 x)
    (endpoint_row064_38 x)
    (endpoint_row064_39 x)
    (endpoint_row064_40 x)
    (endpoint_row064_41 x)
    (endpoint_row064_42 x)
    (endpoint_row064_43 x)
    (endpoint_row064_44 x)
    (endpoint_row064_45 x)
    (endpoint_row064_46 x)
    (endpoint_row064_47 x)
    i

/-! ### 3. The Picone endpoint coefficients at h = 1 -/

theorem beta053_zero_pole064 : beta053 0 1 = 0 := by norm_num [beta053]
theorem beta053_one_pole064 : beta053 1 1 = -1 := by norm_num [beta053]
theorem beta053_two_pole064 : beta053 2 1 = -2 := by norm_num [beta053]

/-! ### 4. The assembled endpoint statement -/

/-- The whole combined boundary expression vanishes at the pole on a P0-fixed vector. -/
theorem total_boundary_pole_zero (x1 : Fin 48 → ℝ)
    (hP0 : KWProjector054.project054 0 x1 = x1) :
    KWDensity055.quad055 (KWDensity055.T1055 1 0) x1
      + ∑ k : Fin 3, KWPicone053.beta053 ((k : ℕ) : ℝ) 1
          * KWProjector054.sqNorm054 (KWProjector054.project054 k x1) = 0 := by
  have hT : ∀ i, T1055 1 0 x1 i = 0 := by
    intro i
    have h := congrFun (T1055_pole_project054_zero x1) i
    rw [hP0] at h
    simpa using h
  have h1 : project054 1 x1 = 0 := by
    funext i
    show project054 1 x1 i = 0
    have h := project054_orth_one_zero x1 i
    rwa [hP0] at h
  have h2 : project054 2 x1 = 0 := by
    funext i
    show project054 2 x1 i = 0
    have h := project054_orth_two_zero x1 i
    rwa [hP0] at h
  have hq : quad055 (T1055 1 0) x1 = 0 := by
    simp only [quad055, hT, mul_zero, Finset.sum_const_zero]
  have hz : sqNorm054 (0 : Fin 48 → ℝ) = 0 := by
    simp [sqNorm054]
  rw [hq, Fin.sum_univ_three, h1, h2, hz]
  norm_num [beta053]

end KWEndpoint064

#print axioms KWEndpoint064.T1055_pole_project054_zero
#print axioms KWEndpoint064.total_boundary_pole_zero
