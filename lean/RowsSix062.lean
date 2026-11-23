/-
Packet 062 lane C: explicit row actions for the four six-dimensional blocks (24 rows).  Frozen input: MatrixData062 (byte-pinned).
Each row holds for ARBITRARY transformed y and 0<h<1, with explicit coefficients derived from the
accepted literal V1055 rows (Rows057) and the literal projector data (ProjectorData054), NOT from
an assumed certificate.  The absent coordinates on the right-hand side are the off-block zeros.
-/
import MatrixData062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWMatrix062

open KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

/-- Row 2 (block 0): the pairing of column 2 against an arbitrary transformed vector. -/
theorem row062_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 2) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 2 + ((-4 : ℝ) * h ^ 1) * y 12 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_2, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_3]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 3 (block 0): the pairing of column 3 against an arbitrary transformed vector. -/
theorem row062_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 3) (toOriginal062 y) = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 3 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 12 + ((-5 : ℝ)) * y 29 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_3, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_9]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 12 (block 0): the pairing of column 12 against an arbitrary transformed vector. -/
theorem row062_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 12) (toOriginal062 y) = ((-4 : ℝ) * h ^ 1) * y 2 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 3 + (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) * y 12 + ((-4 : ℝ)) * y 38 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_12, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_17, v1_row057_19]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 28 (block 0): the pairing of column 28 against an arbitrary transformed vector. -/
theorem row062_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 28) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 28 + ((4 : ℝ) * h ^ 1) * y 38 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_28, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_30]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 29 (block 0): the pairing of column 29 against an arbitrary transformed vector. -/
theorem row062_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 29) (toOriginal062 y) = ((-5 : ℝ)) * y 3 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 29 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 38 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_29, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_36]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 38 (block 0): the pairing of column 38 against an arbitrary transformed vector. -/
theorem row062_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 38) (toOriginal062 y) = ((-4 : ℝ)) * y 12 + ((4 : ℝ) * h ^ 1) * y 28 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 29 + (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) * y 38 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_38, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_40, v1_row057_44]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 4 (block 1): the pairing of column 4 against an arbitrary transformed vector. -/
theorem row062_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 4) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 4 + ((4 : ℝ) * h ^ 1) * y 14 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_4, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_6]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 5 (block 1): the pairing of column 5 against an arbitrary transformed vector. -/
theorem row062_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 5) (toOriginal062 y) = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 5 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 14 + ((5 : ℝ)) * y 27 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_5, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_12]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 14 (block 1): the pairing of column 14 against an arbitrary transformed vector. -/
theorem row062_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 14) (toOriginal062 y) = ((4 : ℝ) * h ^ 1) * y 4 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 5 + (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) * y 14 + ((4 : ℝ)) * y 36 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_14, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_16, v1_row057_20]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 26 (block 1): the pairing of column 26 against an arbitrary transformed vector. -/
theorem row062_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 26) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 26 + ((-4 : ℝ) * h ^ 1) * y 36 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_26, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_27]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 27 (block 1): the pairing of column 27 against an arbitrary transformed vector. -/
theorem row062_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 27) (toOriginal062 y) = ((5 : ℝ)) * y 5 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 27 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 36 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_27, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_33]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 36 (block 1): the pairing of column 36 against an arbitrary transformed vector. -/
theorem row062_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 36) (toOriginal062 y) = ((4 : ℝ)) * y 14 + ((-4 : ℝ) * h ^ 1) * y 26 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 27 + (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) * y 36 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_36, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_41, v1_row057_43]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 6 (block 2): the pairing of column 6 against an arbitrary transformed vector. -/
theorem row062_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 6) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 6 + ((-4 : ℝ) * h ^ 1) * y 16 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 18 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_6, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_18]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 16 (block 2): the pairing of column 16 against an arbitrary transformed vector. -/
theorem row062_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 16) (toOriginal062 y) = ((-4 : ℝ) * h ^ 1) * y 6 + (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 16 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 18 + ((4 : ℝ)) * y 44 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_16, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_4, v1_row057_8]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 18 (block 2): the pairing of column 18 against an arbitrary transformed vector. -/
theorem row062_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 18) (toOriginal062 y) = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 6 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 16 + (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 18 + ((-6 : ℝ)) * y 46 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs13 : sCurve061 h ^ 13 = sCurve061 h * (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs14 : sCurve061 h ^ 14 = (1 - h ^ 2) ^ 7 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_18, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_10, v1_row057_14]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  ring

/-- Row 31 (block 2): the pairing of column 31 against an arbitrary transformed vector. -/
theorem row062_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 31) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 31 + ((4 : ℝ) * h ^ 1) * y 44 + (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 46 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_31, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_39]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 44 (block 2): the pairing of column 44 against an arbitrary transformed vector. -/
theorem row062_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 44) (toOriginal062 y) = ((4 : ℝ)) * y 16 + ((4 : ℝ) * h ^ 1) * y 31 + (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 44 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 46 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_44, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_29, v1_row057_31]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 46 (block 2): the pairing of column 46 against an arbitrary transformed vector. -/
theorem row062_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 46) (toOriginal062 y) = ((-6 : ℝ)) * y 18 + (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 31 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 44 + (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 46 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs13 : sCurve061 h ^ 13 = sCurve061 h * (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs14 : sCurve061 h ^ 14 = (1 - h ^ 2) ^ 7 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_46, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_35, v1_row057_37]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  ring

/-- Row 7 (block 3): the pairing of column 7 against an arbitrary transformed vector. -/
theorem row062_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 7) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 7 + ((4 : ℝ) * h ^ 1) * y 20 + (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 22 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_7, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_15]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 20 (block 3): the pairing of column 20 against an arbitrary transformed vector. -/
theorem row062_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 20) (toOriginal062 y) = ((4 : ℝ) * h ^ 1) * y 7 + (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 20 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 22 + ((-4 : ℝ)) * y 40 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_20, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_5, v1_row057_7]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 22 (block 3): the pairing of column 22 against an arbitrary transformed vector. -/
theorem row062_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 22) (toOriginal062 y) = (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 7 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 20 + (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 22 + ((6 : ℝ)) * y 42 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs13 : sCurve061 h ^ 13 = sCurve061 h * (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs14 : sCurve061 h ^ 14 = (1 - h ^ 2) ^ 7 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_22, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_11, v1_row057_13]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  ring

/-- Row 30 (block 3): the pairing of column 30 against an arbitrary transformed vector. -/
theorem row062_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 30) (toOriginal062 y) = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) * y 30 + ((-4 : ℝ) * h ^ 1) * y 40 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 42 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_30, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_42]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 40 (block 3): the pairing of column 40 against an arbitrary transformed vector. -/
theorem row062_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 40) (toOriginal062 y) = ((-4 : ℝ)) * y 20 + ((-4 : ℝ) * h ^ 1) * y 30 + (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 40 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 42 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_40, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_28, v1_row057_32]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 42 (block 3): the pairing of column 42 against an arbitrary transformed vector. -/
theorem row062_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 42) (toOriginal062 y) = ((6 : ℝ)) * y 22 + (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) * y 30 + (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 40 + (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 42 := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) := by rw [← hs2]; ring
  have hs4 : sCurve061 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs5 : sCurve061 h ^ 5 = sCurve061 h * (1 - h ^ 2) ^ 2 := by rw [← hs2]; ring
  have hs6 : sCurve061 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs7 : sCurve061 h ^ 7 = sCurve061 h * (1 - h ^ 2) ^ 3 := by rw [← hs2]; ring
  have hs8 : sCurve061 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs13 : sCurve061 h ^ 13 = sCurve061 h * (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  have hs14 : sCurve061 h ^ 14 = (1 - h ^ 2) ^ 7 := by rw [← hs2]; ring
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_42, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_34, v1_row057_38]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  ring

end KWMatrix062
