/-
Packet 062 lane A: explicit row actions for the eight two-dimensional blocks (16 rows).  Frozen input: MatrixData062 (byte-pinned).
Each row holds for ARBITRARY transformed y and 0<h<1, with explicit coefficients derived from the
accepted literal V1055 rows (Rows057) and the literal projector data (ProjectorData054), NOT from
an assumed certificate.  The absent coordinates on the right-hand side are the off-block zeros.
-/
import MatrixData062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWMatrix062

open KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

/-- Row 0 (block 6): the pairing of column 0 against an arbitrary transformed vector. -/
theorem row062_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 0) (toOriginal062 y) = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 0 + ((5 : ℝ)) * y 25 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_0, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_0]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 25 (block 6): the pairing of column 25 against an arbitrary transformed vector. -/
theorem row062_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 25) (toOriginal062 y) = ((5 : ℝ)) * y 0 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 25 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_25, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_45]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 1 (block 7): the pairing of column 1 against an arbitrary transformed vector. -/
theorem row062_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 1) (toOriginal062 y) = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 1 + ((-5 : ℝ)) * y 24 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_1, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_21]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 24 (block 7): the pairing of column 24 against an arbitrary transformed vector. -/
theorem row062_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 24) (toOriginal062 y) = ((-5 : ℝ)) * y 1 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 24 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_24, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_24]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 8 (block 8): the pairing of column 8 against an arbitrary transformed vector. -/
theorem row062_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 8) (toOriginal062 y) = (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 8 + ((-6 : ℝ)) * y 35 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_8, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_1, v1_row057_23]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 35 (block 8): the pairing of column 35 against an arbitrary transformed vector. -/
theorem row062_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 35) (toOriginal062 y) = ((-6 : ℝ)) * y 8 + (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 35 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_35, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_26, v1_row057_46]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 9 (block 9): the pairing of column 9 against an arbitrary transformed vector. -/
theorem row062_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 9) (toOriginal062 y) = (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 9 + ((14 : ℝ)) * y 34 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_9, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_1, v1_row057_23]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 34 (block 9): the pairing of column 34 against an arbitrary transformed vector. -/
theorem row062_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 34) (toOriginal062 y) = ((14 : ℝ)) * y 9 + (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 34 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_34, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_26, v1_row057_46]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 10 (block 10): the pairing of column 10 against an arbitrary transformed vector. -/
theorem row062_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 10) (toOriginal062 y) = (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 10 + ((-14 : ℝ)) * y 33 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_10, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_2, v1_row057_22]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 33 (block 10): the pairing of column 33 against an arbitrary transformed vector. -/
theorem row062_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 33) (toOriginal062 y) = ((-14 : ℝ)) * y 10 + (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 33 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_33, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_25, v1_row057_47]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 11 (block 11): the pairing of column 11 against an arbitrary transformed vector. -/
theorem row062_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 11) (toOriginal062 y) = (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 11 + ((6 : ℝ)) * y 32 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_11, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_2, v1_row057_22]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 32 (block 11): the pairing of column 32 against an arbitrary transformed vector. -/
theorem row062_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 32) (toOriginal062 y) = ((6 : ℝ)) * y 11 + (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 32 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_32, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    zero_div, one_mul, mul_one, sub_zero, zero_sub, neg_zero]
  rw [v1_row057_25, v1_row057_47]
  simp only [toOriginal062_slot_0, toOriginal062_slot_1, toOriginal062_slot_2, toOriginal062_slot_3, toOriginal062_slot_4, toOriginal062_slot_5, toOriginal062_slot_6, toOriginal062_slot_7, toOriginal062_slot_8, toOriginal062_slot_9, toOriginal062_slot_10, toOriginal062_slot_11, toOriginal062_slot_12, toOriginal062_slot_13, toOriginal062_slot_14, toOriginal062_slot_15, toOriginal062_slot_16, toOriginal062_slot_17, toOriginal062_slot_18, toOriginal062_slot_19, toOriginal062_slot_20, toOriginal062_slot_21, toOriginal062_slot_22, toOriginal062_slot_23, toOriginal062_slot_24, toOriginal062_slot_25, toOriginal062_slot_26, toOriginal062_slot_27, toOriginal062_slot_28, toOriginal062_slot_29, toOriginal062_slot_30, toOriginal062_slot_31, toOriginal062_slot_32, toOriginal062_slot_33, toOriginal062_slot_34, toOriginal062_slot_35, toOriginal062_slot_36, toOriginal062_slot_37, toOriginal062_slot_38, toOriginal062_slot_39, toOriginal062_slot_40, toOriginal062_slot_41, toOriginal062_slot_42, toOriginal062_slot_43, toOriginal062_slot_44, toOriginal062_slot_45, toOriginal062_slot_46, toOriginal062_slot_47]
  simp only [lambda053, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Row 13 (block 12): the pairing of column 13 against an arbitrary transformed vector. -/
theorem row062_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 13) (toOriginal062 y) = (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 13 + ((-4 : ℝ)) * y 39 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_13, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

/-- Row 39 (block 12): the pairing of column 39 against an arbitrary transformed vector. -/
theorem row062_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 39) (toOriginal062 y) = ((-4 : ℝ)) * y 13 + (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 39 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_39, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

/-- Row 15 (block 13): the pairing of column 15 against an arbitrary transformed vector. -/
theorem row062_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 15) (toOriginal062 y) = (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 15 + ((4 : ℝ)) * y 37 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_15, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

/-- Row 37 (block 13): the pairing of column 37 against an arbitrary transformed vector. -/
theorem row062_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualPair062 h (column062 37) (toOriginal062 y) = ((4 : ℝ)) * y 15 + (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 37 := by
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
  simp only [residualPair062, sum_univ_48_057, Fin.sum_univ_three, column062_37, proj0_slot_0, proj0_slot_1, proj0_slot_2, proj0_slot_3, proj0_slot_4, proj0_slot_5, proj0_slot_6, proj0_slot_7, proj0_slot_8, proj0_slot_9, proj0_slot_10, proj0_slot_11, proj0_slot_12, proj0_slot_13, proj0_slot_14, proj0_slot_15, proj0_slot_16, proj0_slot_17, proj0_slot_18, proj0_slot_19, proj0_slot_20, proj0_slot_21, proj0_slot_22, proj0_slot_23, proj0_slot_24, proj0_slot_25, proj0_slot_26, proj0_slot_27, proj0_slot_28, proj0_slot_29, proj0_slot_30, proj0_slot_31, proj0_slot_32, proj0_slot_33, proj0_slot_34, proj0_slot_35, proj0_slot_36, proj0_slot_37, proj0_slot_38, proj0_slot_39, proj0_slot_40, proj0_slot_41, proj0_slot_42, proj0_slot_43, proj0_slot_44, proj0_slot_45, proj0_slot_46, proj0_slot_47, proj1_slot_0, proj1_slot_1, proj1_slot_2, proj1_slot_3, proj1_slot_4, proj1_slot_5, proj1_slot_6, proj1_slot_7, proj1_slot_8, proj1_slot_9, proj1_slot_10, proj1_slot_11, proj1_slot_12, proj1_slot_13, proj1_slot_14, proj1_slot_15, proj1_slot_16, proj1_slot_17, proj1_slot_18, proj1_slot_19, proj1_slot_20, proj1_slot_21, proj1_slot_22, proj1_slot_23, proj1_slot_24, proj1_slot_25, proj1_slot_26, proj1_slot_27, proj1_slot_28, proj1_slot_29, proj1_slot_30, proj1_slot_31, proj1_slot_32, proj1_slot_33, proj1_slot_34, proj1_slot_35, proj1_slot_36, proj1_slot_37, proj1_slot_38, proj1_slot_39, proj1_slot_40, proj1_slot_41, proj1_slot_42, proj1_slot_43, proj1_slot_44, proj1_slot_45, proj1_slot_46, proj1_slot_47, proj2_slot_0, proj2_slot_1, proj2_slot_2, proj2_slot_3, proj2_slot_4, proj2_slot_5, proj2_slot_6, proj2_slot_7, proj2_slot_8, proj2_slot_9, proj2_slot_10, proj2_slot_11, proj2_slot_12, proj2_slot_13, proj2_slot_14, proj2_slot_15, proj2_slot_16, proj2_slot_17, proj2_slot_18, proj2_slot_19, proj2_slot_20, proj2_slot_21, proj2_slot_22, proj2_slot_23, proj2_slot_24, proj2_slot_25, proj2_slot_26, proj2_slot_27, proj2_slot_28, proj2_slot_29, proj2_slot_30, proj2_slot_31, proj2_slot_32, proj2_slot_33, proj2_slot_34, proj2_slot_35, proj2_slot_36, proj2_slot_37, proj2_slot_38, proj2_slot_39, proj2_slot_40, proj2_slot_41, proj2_slot_42, proj2_slot_43, proj2_slot_44, proj2_slot_45, proj2_slot_46, proj2_slot_47]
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

end KWMatrix062
