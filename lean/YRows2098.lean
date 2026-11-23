import SourceCheck096
/- Packet 098, lane C -- ACTUAL Y correspondence, rows (8, 9, 10, 11), universal in `j`.
   Table right-hand sides are PARSED from the frozen 097 `Ytab097N`; none is retyped. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace KWYRows2098

open KWPhysK2096 KWSparse097

theorem fvY8 : ((8 : Fin 24) : ℕ) = 8 := rfl
theorem Ytab8_0 (h s : ℝ) : Ytab097N 8 0 h s = 0 := rfl
theorem Ytab8_1 (h s : ℝ) : Ytab097N 8 1 h s = 0 := rfl
theorem Ytab8_2 (h s : ℝ) : Ytab097N 8 2 h s = 0 := rfl
theorem Ytab8_3 (h s : ℝ) : Ytab097N 8 3 h s = 0 := rfl
theorem Ytab8_4 (h s : ℝ) : Ytab097N 8 4 h s = 0 := rfl
theorem Ytab8_5 (h s : ℝ) : Ytab097N 8 5 h s = 0 := rfl
theorem Ytab8_6 (h s : ℝ) : Ytab097N 8 6 h s = 0 := rfl
theorem Ytab8_7 (h s : ℝ) : Ytab097N 8 7 h s = (1 : ℝ) := rfl
theorem Ytab8_8 (h s : ℝ) : Ytab097N 8 8 h s = 0 := rfl
theorem Ytab8_9 (h s : ℝ) : Ytab097N 8 9 h s = 0 := rfl
theorem Ytab8_10 (h s : ℝ) : Ytab097N 8 10 h s = 0 := rfl
theorem Ytab8_11 (h s : ℝ) : Ytab097N 8 11 h s = 0 := rfl
theorem Ytab8_12 (h s : ℝ) : Ytab097N 8 12 h s = 0 := rfl
theorem Ytab8_13 (h s : ℝ) : Ytab097N 8 13 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab8_14 (h s : ℝ) : Ytab097N 8 14 h s = 0 := rfl
theorem Ytab8_15 (h s : ℝ) : Ytab097N 8 15 h s = -(1 : ℝ) / h := rfl
theorem Ytab8_16 (h s : ℝ) : Ytab097N 8 16 h s = 0 := rfl
theorem Ytab8_17 (h s : ℝ) : Ytab097N 8 17 h s = 0 := rfl
theorem Ytab8_18 (h s : ℝ) : Ytab097N 8 18 h s = 0 := rfl
theorem Ytab8_19 (h s : ℝ) : Ytab097N 8 19 h s = 0 := rfl
theorem Ytab8_20 (h s : ℝ) : Ytab097N 8 20 h s = 0 := rfl
theorem Ytab8_21 (h s : ℝ) : Ytab097N 8 21 h s = 0 := rfl
theorem Ytab8_22 (h s : ℝ) : Ytab097N 8 22 h s = 0 := rfl
theorem Ytab8_23 (h s : ℝ) : Ytab097N 8 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row8 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 8 j = Ytab097 t 8 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY8, Ytab8_0, Ytab8_1, Ytab8_2, Ytab8_3, Ytab8_4, Ytab8_5, Ytab8_6, Ytab8_7, Ytab8_8, Ytab8_9, Ytab8_10, Ytab8_11, Ytab8_12, Ytab8_13, Ytab8_14, Ytab8_15, Ytab8_16, Ytab8_17, Ytab8_18, Ytab8_19, Ytab8_20, Ytab8_21, Ytab8_22, Ytab8_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY9 : ((9 : Fin 24) : ℕ) = 9 := rfl
theorem Ytab9_0 (h s : ℝ) : Ytab097N 9 0 h s = 0 := rfl
theorem Ytab9_1 (h s : ℝ) : Ytab097N 9 1 h s = 0 := rfl
theorem Ytab9_2 (h s : ℝ) : Ytab097N 9 2 h s = -(1 : ℝ) / h := rfl
theorem Ytab9_3 (h s : ℝ) : Ytab097N 9 3 h s = 0 := rfl
theorem Ytab9_4 (h s : ℝ) : Ytab097N 9 4 h s = 0 := rfl
theorem Ytab9_5 (h s : ℝ) : Ytab097N 9 5 h s = 0 := rfl
theorem Ytab9_6 (h s : ℝ) : Ytab097N 9 6 h s = 0 := rfl
theorem Ytab9_7 (h s : ℝ) : Ytab097N 9 7 h s = 0 := rfl
theorem Ytab9_8 (h s : ℝ) : Ytab097N 9 8 h s = 0 := rfl
theorem Ytab9_9 (h s : ℝ) : Ytab097N 9 9 h s = 0 := rfl
theorem Ytab9_10 (h s : ℝ) : Ytab097N 9 10 h s = 0 := rfl
theorem Ytab9_11 (h s : ℝ) : Ytab097N 9 11 h s = 0 := rfl
theorem Ytab9_12 (h s : ℝ) : Ytab097N 9 12 h s = (1 : ℝ) / s ^ 2 := rfl
theorem Ytab9_13 (h s : ℝ) : Ytab097N 9 13 h s = 0 := rfl
theorem Ytab9_14 (h s : ℝ) : Ytab097N 9 14 h s = 0 := rfl
theorem Ytab9_15 (h s : ℝ) : Ytab097N 9 15 h s = 0 := rfl
theorem Ytab9_16 (h s : ℝ) : Ytab097N 9 16 h s = 0 := rfl
theorem Ytab9_17 (h s : ℝ) : Ytab097N 9 17 h s = 0 := rfl
theorem Ytab9_18 (h s : ℝ) : Ytab097N 9 18 h s = 0 := rfl
theorem Ytab9_19 (h s : ℝ) : Ytab097N 9 19 h s = 0 := rfl
theorem Ytab9_20 (h s : ℝ) : Ytab097N 9 20 h s = 0 := rfl
theorem Ytab9_21 (h s : ℝ) : Ytab097N 9 21 h s = 0 := rfl
theorem Ytab9_22 (h s : ℝ) : Ytab097N 9 22 h s = (1 : ℝ) / h := rfl
theorem Ytab9_23 (h s : ℝ) : Ytab097N 9 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row9 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 9 j = Ytab097 t 9 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY9, Ytab9_0, Ytab9_1, Ytab9_2, Ytab9_3, Ytab9_4, Ytab9_5, Ytab9_6, Ytab9_7, Ytab9_8, Ytab9_9, Ytab9_10, Ytab9_11, Ytab9_12, Ytab9_13, Ytab9_14, Ytab9_15, Ytab9_16, Ytab9_17, Ytab9_18, Ytab9_19, Ytab9_20, Ytab9_21, Ytab9_22, Ytab9_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY10 : ((10 : Fin 24) : ℕ) = 10 := rfl
theorem Ytab10_0 (h s : ℝ) : Ytab097N 10 0 h s = 0 := rfl
theorem Ytab10_1 (h s : ℝ) : Ytab097N 10 1 h s = 0 := rfl
theorem Ytab10_2 (h s : ℝ) : Ytab097N 10 2 h s = 0 := rfl
theorem Ytab10_3 (h s : ℝ) : Ytab097N 10 3 h s = 0 := rfl
theorem Ytab10_4 (h s : ℝ) : Ytab097N 10 4 h s = 0 := rfl
theorem Ytab10_5 (h s : ℝ) : Ytab097N 10 5 h s = -h / s - (1 : ℝ) / (h * s) := rfl
theorem Ytab10_6 (h s : ℝ) : Ytab097N 10 6 h s = 0 := rfl
theorem Ytab10_7 (h s : ℝ) : Ytab097N 10 7 h s = 0 := rfl
theorem Ytab10_8 (h s : ℝ) : Ytab097N 10 8 h s = 0 := rfl
theorem Ytab10_9 (h s : ℝ) : Ytab097N 10 9 h s = 0 := rfl
theorem Ytab10_10 (h s : ℝ) : Ytab097N 10 10 h s = 0 := rfl
theorem Ytab10_11 (h s : ℝ) : Ytab097N 10 11 h s = -(1 : ℝ) := rfl
theorem Ytab10_12 (h s : ℝ) : Ytab097N 10 12 h s = 0 := rfl
theorem Ytab10_13 (h s : ℝ) : Ytab097N 10 13 h s = (1 : ℝ) / s ^ 2 := rfl
theorem Ytab10_14 (h s : ℝ) : Ytab097N 10 14 h s = 0 := rfl
theorem Ytab10_15 (h s : ℝ) : Ytab097N 10 15 h s = 0 := rfl
theorem Ytab10_16 (h s : ℝ) : Ytab097N 10 16 h s = 0 := rfl
theorem Ytab10_17 (h s : ℝ) : Ytab097N 10 17 h s = 0 := rfl
theorem Ytab10_18 (h s : ℝ) : Ytab097N 10 18 h s = 0 := rfl
theorem Ytab10_19 (h s : ℝ) : Ytab097N 10 19 h s = 0 := rfl
theorem Ytab10_20 (h s : ℝ) : Ytab097N 10 20 h s = 0 := rfl
theorem Ytab10_21 (h s : ℝ) : Ytab097N 10 21 h s = -(1 : ℝ) / h := rfl
theorem Ytab10_22 (h s : ℝ) : Ytab097N 10 22 h s = 0 := rfl
theorem Ytab10_23 (h s : ℝ) : Ytab097N 10 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row10 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 10 j = Ytab097 t 10 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY10, Ytab10_0, Ytab10_1, Ytab10_2, Ytab10_3, Ytab10_4, Ytab10_5, Ytab10_6, Ytab10_7, Ytab10_8, Ytab10_9, Ytab10_10, Ytab10_11, Ytab10_12, Ytab10_13, Ytab10_14, Ytab10_15, Ytab10_16, Ytab10_17, Ytab10_18, Ytab10_19, Ytab10_20, Ytab10_21, Ytab10_22, Ytab10_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY11 : ((11 : Fin 24) : ℕ) = 11 := rfl
theorem Ytab11_0 (h s : ℝ) : Ytab097N 11 0 h s = (1 : ℝ) / h := rfl
theorem Ytab11_1 (h s : ℝ) : Ytab097N 11 1 h s = 0 := rfl
theorem Ytab11_2 (h s : ℝ) : Ytab097N 11 2 h s = 0 := rfl
theorem Ytab11_3 (h s : ℝ) : Ytab097N 11 3 h s = 0 := rfl
theorem Ytab11_4 (h s : ℝ) : Ytab097N 11 4 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab11_5 (h s : ℝ) : Ytab097N 11 5 h s = 0 := rfl
theorem Ytab11_6 (h s : ℝ) : Ytab097N 11 6 h s = 0 := rfl
theorem Ytab11_7 (h s : ℝ) : Ytab097N 11 7 h s = 0 := rfl
theorem Ytab11_8 (h s : ℝ) : Ytab097N 11 8 h s = 0 := rfl
theorem Ytab11_9 (h s : ℝ) : Ytab097N 11 9 h s = 0 := rfl
theorem Ytab11_10 (h s : ℝ) : Ytab097N 11 10 h s = (1 : ℝ) := rfl
theorem Ytab11_11 (h s : ℝ) : Ytab097N 11 11 h s = 0 := rfl
theorem Ytab11_12 (h s : ℝ) : Ytab097N 11 12 h s = 0 := rfl
theorem Ytab11_13 (h s : ℝ) : Ytab097N 11 13 h s = 0 := rfl
theorem Ytab11_14 (h s : ℝ) : Ytab097N 11 14 h s = (1 : ℝ) / s ^ 2 := rfl
theorem Ytab11_15 (h s : ℝ) : Ytab097N 11 15 h s = 0 := rfl
theorem Ytab11_16 (h s : ℝ) : Ytab097N 11 16 h s = 0 := rfl
theorem Ytab11_17 (h s : ℝ) : Ytab097N 11 17 h s = 0 := rfl
theorem Ytab11_18 (h s : ℝ) : Ytab097N 11 18 h s = 0 := rfl
theorem Ytab11_19 (h s : ℝ) : Ytab097N 11 19 h s = 0 := rfl
theorem Ytab11_20 (h s : ℝ) : Ytab097N 11 20 h s = 0 := rfl
theorem Ytab11_21 (h s : ℝ) : Ytab097N 11 21 h s = 0 := rfl
theorem Ytab11_22 (h s : ℝ) : Ytab097N 11 22 h s = 0 := rfl
theorem Ytab11_23 (h s : ℝ) : Ytab097N 11 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row11 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 11 j = Ytab097 t 11 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY11, Ytab11_0, Ytab11_1, Ytab11_2, Ytab11_3, Ytab11_4, Ytab11_5, Ytab11_6, Ytab11_7, Ytab11_8, Ytab11_9, Ytab11_10, Ytab11_11, Ytab11_12, Ytab11_13, Ytab11_14, Ytab11_15, Ytab11_16, Ytab11_17, Ytab11_18, Ytab11_19, Ytab11_20, Ytab11_21, Ytab11_22, Ytab11_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWYRows2098
