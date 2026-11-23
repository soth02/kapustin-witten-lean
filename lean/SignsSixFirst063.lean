/-
Packet 063 lane B: blocks 0 and 1 (six-dimensional), signed split into two 3×3 halves and both half signs.
-/
import SmallForm063
import SignsTwo062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWResidual063

open KWMatrix062 KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

/-- Block 0 (original slots [2, 3, 12, 28, 29, 38]): the restricted residual form equals the signed split
`(Q(A+B)(u+Dv) + Q(A-B)(u-Dv)) / (2h²)`, D = diag(-1, 1, 1), derived from the literal accepted rows. -/
theorem larger_split063_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 0 y)) = (1 / (2 * h ^ 2)) * (Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) (0 : ℝ) ((-4 : ℝ) * h ^ 3) ((2 : ℝ)) ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((8 : ℝ) + (8 : ℝ) * h ^ 2) (y 2 - y 28) (y 3 + y 29) (y 12 + y 38) + Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) (0 : ℝ) ((-4 : ℝ) * h ^ 3) ((2 : ℝ) + (10 : ℝ) * h ^ 2) ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((8 : ℝ) + (16 : ℝ) * h ^ 2) (y 2 + y 28) (y 3 - y 29) (y 12 - y 38)) := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) ^ 1 := by rw [← hs2]; ring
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
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_2 h h0 h1, rowFun_mask062_3 h h0 h1, rowFun_mask062_12 h h0 h1, rowFun_mask062_28 h h0 h1, rowFun_mask062_29 h h0 h1, rowFun_mask062_38 h h0 h1, blockOf062_2, blockOf062_3, blockOf062_12, blockOf062_28, blockOf062_29, blockOf062_38, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_2 h h0 h1, row062_3 h h0 h1, row062_12 h h0 h1, row062_28 h h0 h1, row062_29 h h0 h1, row062_38 h h0 h1]
  simp only [Q3]
  field_simp
  ring_nf
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  all_goals ring

theorem pivot063_0p_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_0p_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) - (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) - (0 : ℝ) ^ 2 = (4 : ℝ) * (1 - h ^ 2) ^ 1 + (12 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_0p_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) * ((8 : ℝ) + (8 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ)) * ((-4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (8 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) * ((8 : ℝ) + (8 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ)) * ((-4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (8 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 = (32 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (128 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (160 : ℝ) * h ^ 8 := by linear_combination (((-32 : ℝ) + (-128 : ℝ) * h ^ 2 + (-160 : ℝ) * h ^ 4 + (-64 : ℝ) * h ^ 6)) * hs2
  rw [e]
  positivity

theorem pivot063_0m_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_0m_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) - (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) - (0 : ℝ) ^ 2 = (4 : ℝ) * (1 - h ^ 2) ^ 2 + (36 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 1 + (72 : ℝ) * h ^ 4 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_0m_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((8 : ℝ) + (16 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((-4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((8 : ℝ) + (16 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((-4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 = (192 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 3 + (1312 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (2752 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (1536 : ℝ) * h ^ 8 := by linear_combination (((-32 : ℝ) + (-128 : ℝ) * h ^ 2 + (-160 : ℝ) * h ^ 4 + (-64 : ℝ) * h ^ 6)) * hs2
  rw [e]
  positivity

theorem larger_block_nonneg063_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 0 y)) := by
  rw [larger_split063_0 h h0 h1 y]
  apply mul_nonneg (by positivity)
  apply add_nonneg
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_0p_a h h0 h1) (pivot063_0p_D2 h h0 h1) (pivot063_0p_D3 h h0 h1)
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_0m_a h h0 h1) (pivot063_0m_D2 h h0 h1) (pivot063_0m_D3 h h0 h1)

/-- Block 1 (original slots [4, 5, 14, 26, 27, 36]): the restricted residual form equals the signed split
`(Q(A+B)(u+Dv) + Q(A-B)(u-Dv)) / (2h²)`, D = diag(-1, 1, 1), derived from the literal accepted rows. -/
theorem larger_split063_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 1 y)) = (1 / (2 * h ^ 2)) * (Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) (0 : ℝ) ((4 : ℝ) * h ^ 3) ((2 : ℝ) + (10 : ℝ) * h ^ 2) ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((8 : ℝ) + (16 : ℝ) * h ^ 2) (y 4 - y 26) (y 5 + y 27) (y 14 + y 36) + Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) (0 : ℝ) ((4 : ℝ) * h ^ 3) ((2 : ℝ)) ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((8 : ℝ) + (8 : ℝ) * h ^ 2) (y 4 + y 26) (y 5 - y 27) (y 14 - y 36)) := by
  have hs2 := sCurve061_sq h0 h1
  have hh : h ≠ 0 := h0.ne'
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : sCurve061 h ≠ 0 := sCurve061_ne_zero h0 h1
  have hs3 : sCurve061 h ^ 3 = sCurve061 h * (1 - h ^ 2) ^ 1 := by rw [← hs2]; ring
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
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_4 h h0 h1, rowFun_mask062_5 h h0 h1, rowFun_mask062_14 h h0 h1, rowFun_mask062_26 h h0 h1, rowFun_mask062_27 h h0 h1, rowFun_mask062_36 h h0 h1, blockOf062_4, blockOf062_5, blockOf062_14, blockOf062_26, blockOf062_27, blockOf062_36, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_4 h h0 h1, row062_5 h h0 h1, row062_14 h h0 h1, row062_26 h h0 h1, row062_27 h h0 h1, row062_36 h h0 h1]
  simp only [Q3]
  field_simp
  ring_nf
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  all_goals ring

theorem pivot063_1p_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_1p_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) - (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) - (0 : ℝ) ^ 2 = (4 : ℝ) * (1 - h ^ 2) ^ 2 + (36 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 1 + (72 : ℝ) * h ^ 4 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_1p_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((8 : ℝ) + (16 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((8 : ℝ) + (16 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ) + (10 : ℝ) * h ^ 2) * ((4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 = (192 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 3 + (1312 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (2752 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (1536 : ℝ) * h ^ 8 := by linear_combination (((-32 : ℝ) + (-128 : ℝ) * h ^ 2 + (-160 : ℝ) * h ^ 4 + (-64 : ℝ) * h ^ 6)) * hs2
  rw [e]
  positivity

theorem pivot063_1m_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_1m_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) - (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) - (0 : ℝ) ^ 2 = (4 : ℝ) * (1 - h ^ 2) ^ 1 + (12 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_1m_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) * ((8 : ℝ) + (8 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ)) * ((4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (8 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((2 : ℝ)) * ((8 : ℝ) + (8 : ℝ) * h ^ 2) + 2 * (0 : ℝ) * ((4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((2 : ℝ)) * ((4 : ℝ) * h ^ 3) ^ 2 - ((8 : ℝ) + (8 : ℝ) * h ^ 2) * (0 : ℝ) ^ 2 = (32 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (128 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (160 : ℝ) * h ^ 8 := by linear_combination (((-32 : ℝ) + (-128 : ℝ) * h ^ 2 + (-160 : ℝ) * h ^ 4 + (-64 : ℝ) * h ^ 6)) * hs2
  rw [e]
  positivity

theorem larger_block_nonneg063_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 1 y)) := by
  rw [larger_split063_1 h h0 h1 y]
  apply mul_nonneg (by positivity)
  apply add_nonneg
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_1p_a h h0 h1) (pivot063_1p_D2 h h0 h1) (pivot063_1p_D3 h h0 h1)
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_1m_a h h0 h1) (pivot063_1m_D2 h h0 h1) (pivot063_1m_D3 h h0 h1)

end KWResidual063
