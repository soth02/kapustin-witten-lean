/-
Packet 062 lane B: explicit row actions for the two four-dimensional blocks (8 rows).  Frozen input: MatrixData062 (byte-pinned).
Each row holds for ARBITRARY transformed y and 0<h<1, with explicit coefficients derived from the
accepted literal V1055 rows (Rows057) and the literal projector data (ProjectorData054), NOT from
an assumed certificate.  The absent coordinates on the right-hand side are the off-block zeros.
-/
import MatrixData062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWMatrix062

open KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

/-- Row 17 (block 4): the pairing of column 17 against an arbitrary transformed vector. -/
theorem row062_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 17) (toOriginal062 y) = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 17 + (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 19 + ((4 : ℝ)) * y 45 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_17, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

/-- Row 19 (block 4): the pairing of column 19 against an arbitrary transformed vector. -/
theorem row062_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 19) (toOriginal062 y) = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 17 + (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 19 + ((14 : ℝ)) * y 47 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_19, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_10, v1_row057_14]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  ring

/-- Row 45 (block 4): the pairing of column 45 against an arbitrary transformed vector. -/
theorem row062_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 45) (toOriginal062 y) = ((4 : ℝ)) * y 17 + (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 45 + (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 47 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_45, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

/-- Row 47 (block 4): the pairing of column 47 against an arbitrary transformed vector. -/
theorem row062_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 47) (toOriginal062 y) = ((14 : ℝ)) * y 19 + (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 45 + (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 47 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_47, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_35, v1_row057_37]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  ring

/-- Row 21 (block 5): the pairing of column 21 against an arbitrary transformed vector. -/
theorem row062_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 21) (toOriginal062 y) = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 21 + (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 23 + ((-4 : ℝ)) * y 41 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_21, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

/-- Row 23 (block 5): the pairing of column 23 against an arbitrary transformed vector. -/
theorem row062_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 23) (toOriginal062 y) = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 21 + (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 23 + ((-14 : ℝ)) * y 43 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_23, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_11, v1_row057_13]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  ring

/-- Row 41 (block 5): the pairing of column 41 against an arbitrary transformed vector. -/
theorem row062_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 41) (toOriginal062 y) = ((-4 : ℝ)) * y 21 + (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) * y 41 + (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 43 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_41, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

/-- Row 43 (block 5): the pairing of column 43 against an arbitrary transformed vector. -/
theorem row062_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 43) (toOriginal062 y) = ((-14 : ℝ)) * y 23 + (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) * y 41 + (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) * y 43 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_43, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_34, v1_row057_38]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  have hs9 : sCurve061 h ^ 9 = sCurve061 h * (1 - h ^ 2) ^ 4 := by rw [← hs2]; ring
  have hs10 : sCurve061 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs11 : sCurve061 h ^ 11 = sCurve061 h * (1 - h ^ 2) ^ 5 := by rw [← hs2]; ring
  have hs12 : sCurve061 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← hs2]; ring
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  ring

end KWMatrix062
