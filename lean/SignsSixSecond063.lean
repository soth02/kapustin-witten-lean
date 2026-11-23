/-
Packet 063 lane C: blocks 2 and 3 (six-dimensional), signed split into two 3×3 halves and both half signs.
-/
import SmallForm063
import SignsTwo062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWResidual063

open KWMatrix062 KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

/-- Block 2 (original slots [6, 16, 18, 31, 44, 46]): the restricted residual form equals the signed split
`(Q(A+B)(u+Dv) + Q(A-B)(u-Dv)) / (2h²)`, D = diag(-1, 1, 1), derived from the literal accepted rows. -/
theorem larger_split063_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 2 y)) = (1 / (2 * h ^ 2)) * (Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) ((-4 : ℝ) * h ^ 3) ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) (y 6 - y 31) (y 16 + y 44) (y 18 + y 46) + Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) ((-4 : ℝ) * h ^ 3) ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) (y 6 + y 31) (y 16 - y 44) (y 18 - y 46)) := by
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
  simp only [rowFun_mask062_6 h h0 h1, rowFun_mask062_16 h h0 h1, rowFun_mask062_18 h h0 h1, rowFun_mask062_31 h h0 h1, rowFun_mask062_44 h h0 h1, rowFun_mask062_46 h h0 h1, blockOf062_6, blockOf062_16, blockOf062_18, blockOf062_31, blockOf062_44, blockOf062_46, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_6 h h0 h1, row062_16 h h0 h1, row062_18 h h0 h1, row062_31 h h0 h1, row062_44 h h0 h1, row062_46 h h0 h1]
  simp only [Q3]
  field_simp
  ring_nf
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  all_goals ring

theorem pivot063_2p_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_2p_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((-4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((-4 : ℝ) * h ^ 3) ^ 2 = (8 : ℝ) * (1 - h ^ 2) ^ 3 + (80 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 2 + (200 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 1 + (80 : ℝ) * h ^ 6 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_2p_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((-4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((-4 : ℝ) * h ^ 3) ^ 2 = (96 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 3 + (960 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (2080 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (1600 : ℝ) * h ^ 8 := by linear_combination (((-64 : ℝ) + (-448 : ℝ) * h ^ 2 + (-576 : ℝ) * h ^ 4 + (-448 : ℝ) * h ^ 6 + (-384 : ℝ) * h ^ 8)) * hs2
  rw [e]
  positivity

theorem pivot063_2m_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_2m_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((-4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((-4 : ℝ) * h ^ 3) ^ 2 = (8 : ℝ) * (1 - h ^ 2) ^ 3 + (64 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 2 + (136 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 1 + (32 : ℝ) * h ^ 6 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_2m_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((-4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((-4 : ℝ) * h ^ 3) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((-4 : ℝ) * h ^ 3) ^ 2 = (192 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 3 + (1536 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (2944 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (1024 : ℝ) * h ^ 8 := by linear_combination (((-64 : ℝ) + (-320 : ℝ) * h ^ 2 + (-320 : ℝ) * h ^ 4 + (-320 : ℝ) * h ^ 6 + (-384 : ℝ) * h ^ 8)) * hs2
  rw [e]
  positivity

theorem larger_block_nonneg063_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 2 y)) := by
  rw [larger_split063_2 h h0 h1 y]
  apply mul_nonneg (by positivity)
  apply add_nonneg
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_2p_a h h0 h1) (pivot063_2p_D2 h h0 h1) (pivot063_2p_D3 h h0 h1)
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_2m_a h h0 h1) (pivot063_2m_D2 h h0 h1) (pivot063_2m_D3 h h0 h1)

/-- Block 3 (original slots [7, 20, 22, 30, 40, 42]): the restricted residual form equals the signed split
`(Q(A+B)(u+Dv) + Q(A-B)(u-Dv)) / (2h²)`, D = diag(-1, 1, 1), derived from the literal accepted rows. -/
theorem larger_split063_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 3 y)) = (1 / (2 * h ^ 2)) * (Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) ((4 : ℝ) * h ^ 3) ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) (y 7 - y 30) (y 20 + y 40) (y 22 + y 42) + Q3 ((2 : ℝ) + (4 : ℝ) * h ^ 2) ((4 : ℝ) * h ^ 3) ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) (y 7 + y 30) (y 20 - y 40) (y 22 - y 42)) := by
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
  simp only [rowFun_mask062_7 h h0 h1, rowFun_mask062_20 h h0 h1, rowFun_mask062_22 h h0 h1, rowFun_mask062_30 h h0 h1, rowFun_mask062_40 h h0 h1, rowFun_mask062_42 h h0 h1, blockOf062_7, blockOf062_20, blockOf062_22, blockOf062_30, blockOf062_40, blockOf062_42, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_7 h h0 h1, row062_20 h h0 h1, row062_22 h h0 h1, row062_30 h h0 h1, row062_40 h h0 h1, row062_42 h h0 h1]
  simp only [Q3]
  field_simp
  ring_nf
  try simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  all_goals ring

theorem pivot063_3p_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_3p_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((4 : ℝ) * h ^ 3) ^ 2 = (8 : ℝ) * (1 - h ^ 2) ^ 3 + (64 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 2 + (136 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 1 + (32 : ℝ) * h ^ 6 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_3p_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((4 : ℝ) * h ^ 3) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((4 : ℝ) * h ^ 3) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (12 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((4 : ℝ) * h ^ 3) ^ 2 = (192 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 3 + (1536 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (2944 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (1024 : ℝ) * h ^ 8 := by linear_combination (((-64 : ℝ) + (-320 : ℝ) * h ^ 2 + (-320 : ℝ) * h ^ 4 + (-320 : ℝ) * h ^ 6 + (-384 : ℝ) * h ^ 8)) * hs2
  rw [e]
  positivity

theorem pivot063_3m_a (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) = (2 : ℝ) * (1 - h ^ 2) ^ 1 + (6 : ℝ) * h ^ 2 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_3m_D2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 < ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) - ((4 : ℝ) * h ^ 3) ^ 2 = (8 : ℝ) * (1 - h ^ 2) ^ 3 + (80 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 2 + (200 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 1 + (80 : ℝ) * h ^ 6 := by linear_combination ((0 : ℝ)) * hs2
  rw [e]
  positivity

theorem pivot063_3m_D3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((4 : ℝ) * h ^ 3) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((4 : ℝ) * h ^ 3) ^ 2 := by
  have hs2 := sCurve061_sq h0 h1
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have e : ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) + 2 * ((4 : ℝ) * h ^ 3) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) - ((2 : ℝ) + (4 : ℝ) * h ^ 2) * ((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1) ^ 2 - ((4 : ℝ) + (20 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) * ((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) ^ 2 - ((8 : ℝ) + (4 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) * ((4 : ℝ) * h ^ 3) ^ 2 = (96 : ℝ) * h ^ 2 * (1 - h ^ 2) ^ 3 + (960 : ℝ) * h ^ 4 * (1 - h ^ 2) ^ 2 + (2080 : ℝ) * h ^ 6 * (1 - h ^ 2) ^ 1 + (1600 : ℝ) * h ^ 8 := by linear_combination (((-64 : ℝ) + (-448 : ℝ) * h ^ 2 + (-576 : ℝ) * h ^ 4 + (-448 : ℝ) * h ^ 6 + (-384 : ℝ) * h ^ 8)) * hs2
  rw [e]
  positivity

theorem larger_block_nonneg063_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 3 y)) := by
  rw [larger_split063_3 h h0 h1 y]
  apply mul_nonneg (by positivity)
  apply add_nonneg
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_3p_a h h0 h1) (pivot063_3p_D2 h h0 h1) (pivot063_3p_D3 h h0 h1)
  · exact Q3_nonneg _ _ _ _ _ _ _ _ _ (pivot063_3m_a h h0 h1) (pivot063_3m_D2 h h0 h1) (pivot063_3m_D3 h h0 h1)

end KWResidual063
