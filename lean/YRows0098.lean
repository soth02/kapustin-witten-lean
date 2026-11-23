import SourceCheck096
/- Packet 098, lane C -- ACTUAL Y correspondence, rows (0, 1, 2, 3), universal in `j`.
   Table right-hand sides are PARSED from the frozen 097 `Ytab097N`; none is retyped. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace KWYRows0098

open KWPhysK2096 KWSparse097

theorem fvY0 : ((0 : Fin 24) : ℕ) = 0 := rfl
theorem Ytab0_0 (h s : ℝ) : Ytab097N 0 0 h s = 0 := rfl
theorem Ytab0_1 (h s : ℝ) : Ytab097N 0 1 h s = 0 := rfl
theorem Ytab0_2 (h s : ℝ) : Ytab097N 0 2 h s = 0 := rfl
theorem Ytab0_3 (h s : ℝ) : Ytab097N 0 3 h s = 0 := rfl
theorem Ytab0_4 (h s : ℝ) : Ytab097N 0 4 h s = 0 := rfl
theorem Ytab0_5 (h s : ℝ) : Ytab097N 0 5 h s = 0 := rfl
theorem Ytab0_6 (h s : ℝ) : Ytab097N 0 6 h s = 0 := rfl
theorem Ytab0_7 (h s : ℝ) : Ytab097N 0 7 h s = 0 := rfl
theorem Ytab0_8 (h s : ℝ) : Ytab097N 0 8 h s = 0 := rfl
theorem Ytab0_9 (h s : ℝ) : Ytab097N 0 9 h s = 0 := rfl
theorem Ytab0_10 (h s : ℝ) : Ytab097N 0 10 h s = 0 := rfl
theorem Ytab0_11 (h s : ℝ) : Ytab097N 0 11 h s = (1 : ℝ) / h := rfl
theorem Ytab0_12 (h s : ℝ) : Ytab097N 0 12 h s = 0 := rfl
theorem Ytab0_13 (h s : ℝ) : Ytab097N 0 13 h s = (1 : ℝ) / h := rfl
theorem Ytab0_14 (h s : ℝ) : Ytab097N 0 14 h s = 0 := rfl
theorem Ytab0_15 (h s : ℝ) : Ytab097N 0 15 h s = 0 := rfl
theorem Ytab0_16 (h s : ℝ) : Ytab097N 0 16 h s = 0 := rfl
theorem Ytab0_17 (h s : ℝ) : Ytab097N 0 17 h s = 0 := rfl
theorem Ytab0_18 (h s : ℝ) : Ytab097N 0 18 h s = 0 := rfl
theorem Ytab0_19 (h s : ℝ) : Ytab097N 0 19 h s = 0 := rfl
theorem Ytab0_20 (h s : ℝ) : Ytab097N 0 20 h s = 0 := rfl
theorem Ytab0_21 (h s : ℝ) : Ytab097N 0 21 h s = -(1 : ℝ) / s ^ 2 := rfl
theorem Ytab0_22 (h s : ℝ) : Ytab097N 0 22 h s = 0 := rfl
theorem Ytab0_23 (h s : ℝ) : Ytab097N 0 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row0 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 0 j = Ytab097 t 0 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY0, Ytab0_0, Ytab0_1, Ytab0_2, Ytab0_3, Ytab0_4, Ytab0_5, Ytab0_6, Ytab0_7, Ytab0_8, Ytab0_9, Ytab0_10, Ytab0_11, Ytab0_12, Ytab0_13, Ytab0_14, Ytab0_15, Ytab0_16, Ytab0_17, Ytab0_18, Ytab0_19, Ytab0_20, Ytab0_21, Ytab0_22, Ytab0_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY1 : ((1 : Fin 24) : ℕ) = 1 := rfl
theorem Ytab1_0 (h s : ℝ) : Ytab097N 1 0 h s = 0 := rfl
theorem Ytab1_1 (h s : ℝ) : Ytab097N 1 1 h s = 0 := rfl
theorem Ytab1_2 (h s : ℝ) : Ytab097N 1 2 h s = -(1 : ℝ) := rfl
theorem Ytab1_3 (h s : ℝ) : Ytab097N 1 3 h s = 0 := rfl
theorem Ytab1_4 (h s : ℝ) : Ytab097N 1 4 h s = 0 := rfl
theorem Ytab1_5 (h s : ℝ) : Ytab097N 1 5 h s = 0 := rfl
theorem Ytab1_6 (h s : ℝ) : Ytab097N 1 6 h s = 0 := rfl
theorem Ytab1_7 (h s : ℝ) : Ytab097N 1 7 h s = 0 := rfl
theorem Ytab1_8 (h s : ℝ) : Ytab097N 1 8 h s = 0 := rfl
theorem Ytab1_9 (h s : ℝ) : Ytab097N 1 9 h s = 0 := rfl
theorem Ytab1_10 (h s : ℝ) : Ytab097N 1 10 h s = 0 := rfl
theorem Ytab1_11 (h s : ℝ) : Ytab097N 1 11 h s = 0 := rfl
theorem Ytab1_12 (h s : ℝ) : Ytab097N 1 12 h s = -(1 : ℝ) / h := rfl
theorem Ytab1_13 (h s : ℝ) : Ytab097N 1 13 h s = 0 := rfl
theorem Ytab1_14 (h s : ℝ) : Ytab097N 1 14 h s = 0 := rfl
theorem Ytab1_15 (h s : ℝ) : Ytab097N 1 15 h s = 0 := rfl
theorem Ytab1_16 (h s : ℝ) : Ytab097N 1 16 h s = 0 := rfl
theorem Ytab1_17 (h s : ℝ) : Ytab097N 1 17 h s = 0 := rfl
theorem Ytab1_18 (h s : ℝ) : Ytab097N 1 18 h s = 0 := rfl
theorem Ytab1_19 (h s : ℝ) : Ytab097N 1 19 h s = 0 := rfl
theorem Ytab1_20 (h s : ℝ) : Ytab097N 1 20 h s = -h / s - (1 : ℝ) / (h * s) := rfl
theorem Ytab1_21 (h s : ℝ) : Ytab097N 1 21 h s = 0 := rfl
theorem Ytab1_22 (h s : ℝ) : Ytab097N 1 22 h s = -(1 : ℝ) / s ^ 2 := rfl
theorem Ytab1_23 (h s : ℝ) : Ytab097N 1 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row1 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 1 j = Ytab097 t 1 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY1, Ytab1_0, Ytab1_1, Ytab1_2, Ytab1_3, Ytab1_4, Ytab1_5, Ytab1_6, Ytab1_7, Ytab1_8, Ytab1_9, Ytab1_10, Ytab1_11, Ytab1_12, Ytab1_13, Ytab1_14, Ytab1_15, Ytab1_16, Ytab1_17, Ytab1_18, Ytab1_19, Ytab1_20, Ytab1_21, Ytab1_22, Ytab1_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY2 : ((2 : Fin 24) : ℕ) = 2 := rfl
theorem Ytab2_0 (h s : ℝ) : Ytab097N 2 0 h s = 0 := rfl
theorem Ytab2_1 (h s : ℝ) : Ytab097N 2 1 h s = (1 : ℝ) := rfl
theorem Ytab2_2 (h s : ℝ) : Ytab097N 2 2 h s = 0 := rfl
theorem Ytab2_3 (h s : ℝ) : Ytab097N 2 3 h s = 0 := rfl
theorem Ytab2_4 (h s : ℝ) : Ytab097N 2 4 h s = 0 := rfl
theorem Ytab2_5 (h s : ℝ) : Ytab097N 2 5 h s = 0 := rfl
theorem Ytab2_6 (h s : ℝ) : Ytab097N 2 6 h s = 0 := rfl
theorem Ytab2_7 (h s : ℝ) : Ytab097N 2 7 h s = 0 := rfl
theorem Ytab2_8 (h s : ℝ) : Ytab097N 2 8 h s = 0 := rfl
theorem Ytab2_9 (h s : ℝ) : Ytab097N 2 9 h s = -(1 : ℝ) / h := rfl
theorem Ytab2_10 (h s : ℝ) : Ytab097N 2 10 h s = 0 := rfl
theorem Ytab2_11 (h s : ℝ) : Ytab097N 2 11 h s = 0 := rfl
theorem Ytab2_12 (h s : ℝ) : Ytab097N 2 12 h s = 0 := rfl
theorem Ytab2_13 (h s : ℝ) : Ytab097N 2 13 h s = 0 := rfl
theorem Ytab2_14 (h s : ℝ) : Ytab097N 2 14 h s = 0 := rfl
theorem Ytab2_15 (h s : ℝ) : Ytab097N 2 15 h s = 0 := rfl
theorem Ytab2_16 (h s : ℝ) : Ytab097N 2 16 h s = 0 := rfl
theorem Ytab2_17 (h s : ℝ) : Ytab097N 2 17 h s = 0 := rfl
theorem Ytab2_18 (h s : ℝ) : Ytab097N 2 18 h s = 0 := rfl
theorem Ytab2_19 (h s : ℝ) : Ytab097N 2 19 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab2_20 (h s : ℝ) : Ytab097N 2 20 h s = 0 := rfl
theorem Ytab2_21 (h s : ℝ) : Ytab097N 2 21 h s = 0 := rfl
theorem Ytab2_22 (h s : ℝ) : Ytab097N 2 22 h s = 0 := rfl
theorem Ytab2_23 (h s : ℝ) : Ytab097N 2 23 h s = -(1 : ℝ) / s ^ 2 := rfl

theorem Y096_eq_Ytab097_row2 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 2 j = Ytab097 t 2 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY2, Ytab2_0, Ytab2_1, Ytab2_2, Ytab2_3, Ytab2_4, Ytab2_5, Ytab2_6, Ytab2_7, Ytab2_8, Ytab2_9, Ytab2_10, Ytab2_11, Ytab2_12, Ytab2_13, Ytab2_14, Ytab2_15, Ytab2_16, Ytab2_17, Ytab2_18, Ytab2_19, Ytab2_20, Ytab2_21, Ytab2_22, Ytab2_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY3 : ((3 : Fin 24) : ℕ) = 3 := rfl
theorem Ytab3_0 (h s : ℝ) : Ytab097N 3 0 h s = 0 := rfl
theorem Ytab3_1 (h s : ℝ) : Ytab097N 3 1 h s = 0 := rfl
theorem Ytab3_2 (h s : ℝ) : Ytab097N 3 2 h s = 0 := rfl
theorem Ytab3_3 (h s : ℝ) : Ytab097N 3 3 h s = 0 := rfl
theorem Ytab3_4 (h s : ℝ) : Ytab097N 3 4 h s = 0 := rfl
theorem Ytab3_5 (h s : ℝ) : Ytab097N 3 5 h s = 0 := rfl
theorem Ytab3_6 (h s : ℝ) : Ytab097N 3 6 h s = 0 := rfl
theorem Ytab3_7 (h s : ℝ) : Ytab097N 3 7 h s = 0 := rfl
theorem Ytab3_8 (h s : ℝ) : Ytab097N 3 8 h s = 0 := rfl
theorem Ytab3_9 (h s : ℝ) : Ytab097N 3 9 h s = 0 := rfl
theorem Ytab3_10 (h s : ℝ) : Ytab097N 3 10 h s = 0 := rfl
theorem Ytab3_11 (h s : ℝ) : Ytab097N 3 11 h s = 0 := rfl
theorem Ytab3_12 (h s : ℝ) : Ytab097N 3 12 h s = 0 := rfl
theorem Ytab3_13 (h s : ℝ) : Ytab097N 3 13 h s = 0 := rfl
theorem Ytab3_14 (h s : ℝ) : Ytab097N 3 14 h s = 0 := rfl
theorem Ytab3_15 (h s : ℝ) : Ytab097N 3 15 h s = 0 := rfl
theorem Ytab3_16 (h s : ℝ) : Ytab097N 3 16 h s = (1 : ℝ) / h := rfl
theorem Ytab3_17 (h s : ℝ) : Ytab097N 3 17 h s = 0 := rfl
theorem Ytab3_18 (h s : ℝ) : Ytab097N 3 18 h s = 0 := rfl
theorem Ytab3_19 (h s : ℝ) : Ytab097N 3 19 h s = 0 := rfl
theorem Ytab3_20 (h s : ℝ) : Ytab097N 3 20 h s = (1 : ℝ) / h := rfl
theorem Ytab3_21 (h s : ℝ) : Ytab097N 3 21 h s = 0 := rfl
theorem Ytab3_22 (h s : ℝ) : Ytab097N 3 22 h s = 0 := rfl
theorem Ytab3_23 (h s : ℝ) : Ytab097N 3 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row3 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 3 j = Ytab097 t 3 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY3, Ytab3_0, Ytab3_1, Ytab3_2, Ytab3_3, Ytab3_4, Ytab3_5, Ytab3_6, Ytab3_7, Ytab3_8, Ytab3_9, Ytab3_10, Ytab3_11, Ytab3_12, Ytab3_13, Ytab3_14, Ytab3_15, Ytab3_16, Ytab3_17, Ytab3_18, Ytab3_19, Ytab3_20, Ytab3_21, Ytab3_22, Ytab3_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWYRows0098
