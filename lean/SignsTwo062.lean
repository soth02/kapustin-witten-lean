/-
Packet 062 (parent): the eight two-dimensional blocks.  Each restricted form is derived from the
helper rows through the mask property (not restated), then shown nonnegative by an explicit
square decomposition `A (r²+q²) + |c| (r±q)²` with `A = d - |c| ≥ 0`.  Two-dimensional blocks only.
-/
import ResidualAssembly062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWMatrix062

open KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

theorem mask062_apply (b : Fin 14) (y : Fin 48 → ℝ) (j : Fin 48) :
    mask062 b y j = if blockOf062 j = b then y j else 0 := rfl


/-- A predicate on `Fin 14` from its 14 literal instances (fast: `assumption`). -/
theorem fin14_forall062 {P : Fin 14 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) : ∀ b, P b := by
  intro b
  fin_cases b <;> assumption

theorem two_block_identity062_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 6 y)) = y 0 * ((((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 0 + ((5 : ℝ)) * y 25) + y 25 * (((5 : ℝ)) * y 0 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 25) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_0 h h0 h1, rowFun_mask062_25 h h0 h1, blockOf062_0, blockOf062_25, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_0 h h0 h1, row062_25 h h0 h1]

theorem two_block_nonneg062_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 6 y)) := by
  rw [two_block_identity062_6 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 0 * ((((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 0 + ((5 : ℝ)) * y 25) + y 25 * (((5 : ℝ)) * y 0 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 25) = ((2 : ℝ) / h ^ 2) * (y 0 ^ 2 + y 25 ^ 2) + (5 : ℝ) * (y 0 + y 25) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem two_block_identity062_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 7 y)) = y 1 * ((((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 1 + ((-5 : ℝ)) * y 24) + y 24 * (((-5 : ℝ)) * y 1 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 24) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_1 h h0 h1, rowFun_mask062_24 h h0 h1, blockOf062_1, blockOf062_24, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_1 h h0 h1, row062_24 h h0 h1]

theorem two_block_nonneg062_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 7 y)) := by
  rw [two_block_identity062_7 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 1 * ((((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 1 + ((-5 : ℝ)) * y 24) + y 24 * (((-5 : ℝ)) * y 1 + (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) * y 24) = ((2 : ℝ) / h ^ 2) * (y 1 ^ 2 + y 24 ^ 2) + (5 : ℝ) * (y 1 - y 24) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem two_block_identity062_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 8 y)) = y 8 * ((((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 8 + ((-6 : ℝ)) * y 35) + y 35 * (((-6 : ℝ)) * y 8 + (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 35) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_8 h h0 h1, rowFun_mask062_35 h h0 h1, blockOf062_8, blockOf062_35, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_8 h h0 h1, row062_35 h h0 h1]

theorem two_block_nonneg062_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 8 y)) := by
  rw [two_block_identity062_8 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 8 * ((((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 8 + ((-6 : ℝ)) * y 35) + y 35 * (((-6 : ℝ)) * y 8 + (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 35) = ((((4 : ℝ)) + ((8 : ℝ)) * h ^ 2) / h ^ 2) * (y 8 ^ 2 + y 35 ^ 2) + (6 : ℝ) * (y 8 - y 35) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem two_block_identity062_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 9 y)) = y 9 * ((((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 9 + ((14 : ℝ)) * y 34) + y 34 * (((14 : ℝ)) * y 9 + (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 34) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_9 h h0 h1, rowFun_mask062_34 h h0 h1, blockOf062_9, blockOf062_34, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_9 h h0 h1, row062_34 h h0 h1]

theorem two_block_nonneg062_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 9 y)) := by
  rw [two_block_identity062_9 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 9 * ((((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 9 + ((14 : ℝ)) * y 34) + y 34 * (((14 : ℝ)) * y 9 + (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 34) = ((((4 : ℝ)) + ((8 : ℝ)) * h ^ 2) / h ^ 2) * (y 9 ^ 2 + y 34 ^ 2) + (14 : ℝ) * (y 9 + y 34) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem two_block_identity062_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 10 y)) = y 10 * ((((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 10 + ((-14 : ℝ)) * y 33) + y 33 * (((-14 : ℝ)) * y 10 + (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 33) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_10 h h0 h1, rowFun_mask062_33 h h0 h1, blockOf062_10, blockOf062_33, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_10 h h0 h1, row062_33 h h0 h1]

theorem two_block_nonneg062_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 10 y)) := by
  rw [two_block_identity062_10 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 10 * ((((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 10 + ((-14 : ℝ)) * y 33) + y 33 * (((-14 : ℝ)) * y 10 + (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) * y 33) = ((((4 : ℝ)) + ((8 : ℝ)) * h ^ 2) / h ^ 2) * (y 10 ^ 2 + y 33 ^ 2) + (14 : ℝ) * (y 10 - y 33) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem two_block_identity062_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 11 y)) = y 11 * ((((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 11 + ((6 : ℝ)) * y 32) + y 32 * (((6 : ℝ)) * y 11 + (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 32) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_11 h h0 h1, rowFun_mask062_32 h h0 h1, blockOf062_11, blockOf062_32, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_11 h h0 h1, row062_32 h h0 h1]

theorem two_block_nonneg062_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 11 y)) := by
  rw [two_block_identity062_11 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 11 * ((((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 11 + ((6 : ℝ)) * y 32) + y 32 * (((6 : ℝ)) * y 11 + (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) * y 32) = ((((4 : ℝ)) + ((8 : ℝ)) * h ^ 2) / h ^ 2) * (y 11 ^ 2 + y 32 ^ 2) + (6 : ℝ) * (y 11 + y 32) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem two_block_identity062_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 12 y)) = y 13 * ((((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 13 + ((-4 : ℝ)) * y 39) + y 39 * (((-4 : ℝ)) * y 13 + (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 39) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_13 h h0 h1, rowFun_mask062_39 h h0 h1, blockOf062_13, blockOf062_39, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_13 h h0 h1, row062_39 h h0 h1]

theorem two_block_nonneg062_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 12 y)) := by
  rw [two_block_identity062_12 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 13 * ((((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 13 + ((-4 : ℝ)) * y 39) + y 39 * (((-4 : ℝ)) * y 13 + (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 39) = ((((0 : ℝ)) + ((16 : ℝ)) * h ^ 2) / h ^ 2) * (y 13 ^ 2 + y 39 ^ 2) + (4 : ℝ) * (y 13 - y 39) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

theorem two_block_identity062_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 (mask062 13 y)) = y 15 * ((((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 15 + ((4 : ℝ)) * y 37) + y 37 * (((4 : ℝ)) * y 15 + (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 37) := by
  rw [residualForm_toOriginal062, sum_univ_48_057]
  simp only [mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  simp only [rowFun_mask062_15 h h0 h1, rowFun_mask062_37 h h0 h1, blockOf062_15, blockOf062_37, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, rowFun062, mask062_apply, blockOf062_0, blockOf062_1, blockOf062_2, blockOf062_3, blockOf062_4, blockOf062_5, blockOf062_6, blockOf062_7, blockOf062_8, blockOf062_9, blockOf062_10, blockOf062_11, blockOf062_12, blockOf062_13, blockOf062_14, blockOf062_15, blockOf062_16, blockOf062_17, blockOf062_18, blockOf062_19, blockOf062_20, blockOf062_21, blockOf062_22, blockOf062_23, blockOf062_24, blockOf062_25, blockOf062_26, blockOf062_27, blockOf062_28, blockOf062_29, blockOf062_30, blockOf062_31, blockOf062_32, blockOf062_33, blockOf062_34, blockOf062_35, blockOf062_36, blockOf062_37, blockOf062_38, blockOf062_39, blockOf062_40, blockOf062_41, blockOf062_42, blockOf062_43, blockOf062_44, blockOf062_45, blockOf062_46, blockOf062_47,
    row062_15 h h0 h1, row062_37 h h0 h1]

theorem two_block_nonneg062_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    0 ≤ residualForm061 h (toOriginal062 (mask062 13 y)) := by
  rw [two_block_identity062_13 h h0 h1 y]
  have hh : h ≠ 0 := h0.ne'
  have key : y 15 * ((((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 15 + ((4 : ℝ)) * y 37) + y 37 * (((4 : ℝ)) * y 15 + (((20 : ℝ) * h ^ 2) / (h ^ 2)) * y 37) = ((((0 : ℝ)) + ((16 : ℝ)) * h ^ 2) / h ^ 2) * (y 15 ^ 2 + y 37 ^ 2) + (4 : ℝ) * (y 15 + y 37) ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

/-- All eight two-dimensional block signs, in the plan's ordering (blocks 6..13). -/
theorem two_block_signs062 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 14, 6 ≤ (b : ℕ) → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)) :=
  fin14_forall062 (P := fun b => 6 ≤ (b : ℕ) → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide))
    (fun _ => two_block_nonneg062_6 h h0 h1)
    (fun _ => two_block_nonneg062_7 h h0 h1)
    (fun _ => two_block_nonneg062_8 h h0 h1)
    (fun _ => two_block_nonneg062_9 h h0 h1)
    (fun _ => two_block_nonneg062_10 h h0 h1)
    (fun _ => two_block_nonneg062_11 h h0 h1)
    (fun _ => two_block_nonneg062_12 h h0 h1)
    (fun _ => two_block_nonneg062_13 h h0 h1)

/-- Conditional assembly with the eight small signs discharged: ONLY the six larger block sign
predicates remain as hypotheses (blocks 0-3 six-dimensional, 4-5 four-dimensional). -/
theorem residual_nonneg_of_six_larger_signs062 (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hsix : ∀ b : Fin 14, (b : ℕ) < 4 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (hfour : ∀ b : Fin 14, 4 ≤ (b : ℕ) → (b : ℕ) < 6 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (x : Fin 48 → ℝ) : 0 ≤ residualForm061 h x :=
  residual_nonneg_of_block_signs062 h h0 h1 hsix hfour (two_block_signs062 h h0 h1) x

end KWMatrix062
