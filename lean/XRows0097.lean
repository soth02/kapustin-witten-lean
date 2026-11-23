import SourceCheck096
/- Packet 097, lane B -- ACTUAL X correspondence, rows [0, 1, 2, 3], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWXRows0097

open KWPhysK2096 KWSparse097

theorem fvX0 : ((0 : Fin 24) : ℕ) = 0 := rfl
theorem Xtab0_0 (h s : ℝ) : Xtab097N 0 0 h s = 0 := rfl
theorem Xtab0_1 (h s : ℝ) : Xtab097N 0 1 h s = 0 := rfl
theorem Xtab0_2 (h s : ℝ) : Xtab097N 0 2 h s = 0 := rfl
theorem Xtab0_3 (h s : ℝ) : Xtab097N 0 3 h s = 0 := rfl
theorem Xtab0_4 (h s : ℝ) : Xtab097N 0 4 h s = 0 := rfl
theorem Xtab0_5 (h s : ℝ) : Xtab097N 0 5 h s = 0 := rfl
theorem Xtab0_6 (h s : ℝ) : Xtab097N 0 6 h s = 0 := rfl
theorem Xtab0_7 (h s : ℝ) : Xtab097N 0 7 h s = 0 := rfl
theorem Xtab0_8 (h s : ℝ) : Xtab097N 0 8 h s = 0 := rfl
theorem Xtab0_9 (h s : ℝ) : Xtab097N 0 9 h s = 0 := rfl
theorem Xtab0_10 (h s : ℝ) : Xtab097N 0 10 h s = 0 := rfl
theorem Xtab0_11 (h s : ℝ) : Xtab097N 0 11 h s = 0 := rfl
theorem Xtab0_12 (h s : ℝ) : Xtab097N 0 12 h s = 0 := rfl
theorem Xtab0_13 (h s : ℝ) : Xtab097N 0 13 h s = 0 := rfl
theorem Xtab0_14 (h s : ℝ) : Xtab097N 0 14 h s = 0 := rfl
theorem Xtab0_15 (h s : ℝ) : Xtab097N 0 15 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab0_16 (h s : ℝ) : Xtab097N 0 16 h s = 0 := rfl
theorem Xtab0_17 (h s : ℝ) : Xtab097N 0 17 h s = 0 := rfl
theorem Xtab0_18 (h s : ℝ) : Xtab097N 0 18 h s = 0 := rfl
theorem Xtab0_19 (h s : ℝ) : Xtab097N 0 19 h s = 0 := rfl
theorem Xtab0_20 (h s : ℝ) : Xtab097N 0 20 h s = 0 := rfl
theorem Xtab0_21 (h s : ℝ) : Xtab097N 0 21 h s = h := rfl
theorem Xtab0_22 (h s : ℝ) : Xtab097N 0 22 h s = 0 := rfl
theorem Xtab0_23 (h s : ℝ) : Xtab097N 0 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row0 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 0 j = Xtab097 t 0 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX0, Xtab0_0, Xtab0_1, Xtab0_2, Xtab0_3, Xtab0_4, Xtab0_5, Xtab0_6, Xtab0_7, Xtab0_8, Xtab0_9, Xtab0_10, Xtab0_11, Xtab0_12, Xtab0_13, Xtab0_14, Xtab0_15, Xtab0_16, Xtab0_17, Xtab0_18, Xtab0_19, Xtab0_20, Xtab0_21, Xtab0_22, Xtab0_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX1 : ((1 : Fin 24) : ℕ) = 1 := rfl
theorem Xtab1_0 (h s : ℝ) : Xtab097N 1 0 h s = 0 := rfl
theorem Xtab1_1 (h s : ℝ) : Xtab097N 1 1 h s = 0 := rfl
theorem Xtab1_2 (h s : ℝ) : Xtab097N 1 2 h s = 0 := rfl
theorem Xtab1_3 (h s : ℝ) : Xtab097N 1 3 h s = 0 := rfl
theorem Xtab1_4 (h s : ℝ) : Xtab097N 1 4 h s = 0 := rfl
theorem Xtab1_5 (h s : ℝ) : Xtab097N 1 5 h s = 0 := rfl
theorem Xtab1_6 (h s : ℝ) : Xtab097N 1 6 h s = 0 := rfl
theorem Xtab1_7 (h s : ℝ) : Xtab097N 1 7 h s = 0 := rfl
theorem Xtab1_8 (h s : ℝ) : Xtab097N 1 8 h s = 0 := rfl
theorem Xtab1_9 (h s : ℝ) : Xtab097N 1 9 h s = 0 := rfl
theorem Xtab1_10 (h s : ℝ) : Xtab097N 1 10 h s = 0 := rfl
theorem Xtab1_11 (h s : ℝ) : Xtab097N 1 11 h s = 0 := rfl
theorem Xtab1_12 (h s : ℝ) : Xtab097N 1 12 h s = 0 := rfl
theorem Xtab1_13 (h s : ℝ) : Xtab097N 1 13 h s = 0 := rfl
theorem Xtab1_14 (h s : ℝ) : Xtab097N 1 14 h s = 0 := rfl
theorem Xtab1_15 (h s : ℝ) : Xtab097N 1 15 h s = 0 := rfl
theorem Xtab1_16 (h s : ℝ) : Xtab097N 1 16 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab1_17 (h s : ℝ) : Xtab097N 1 17 h s = 0 := rfl
theorem Xtab1_18 (h s : ℝ) : Xtab097N 1 18 h s = 0 := rfl
theorem Xtab1_19 (h s : ℝ) : Xtab097N 1 19 h s = 0 := rfl
theorem Xtab1_20 (h s : ℝ) : Xtab097N 1 20 h s = 0 := rfl
theorem Xtab1_21 (h s : ℝ) : Xtab097N 1 21 h s = 0 := rfl
theorem Xtab1_22 (h s : ℝ) : Xtab097N 1 22 h s = h := rfl
theorem Xtab1_23 (h s : ℝ) : Xtab097N 1 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row1 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 1 j = Xtab097 t 1 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX1, Xtab1_0, Xtab1_1, Xtab1_2, Xtab1_3, Xtab1_4, Xtab1_5, Xtab1_6, Xtab1_7, Xtab1_8, Xtab1_9, Xtab1_10, Xtab1_11, Xtab1_12, Xtab1_13, Xtab1_14, Xtab1_15, Xtab1_16, Xtab1_17, Xtab1_18, Xtab1_19, Xtab1_20, Xtab1_21, Xtab1_22, Xtab1_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX2 : ((2 : Fin 24) : ℕ) = 2 := rfl
theorem Xtab2_0 (h s : ℝ) : Xtab097N 2 0 h s = 0 := rfl
theorem Xtab2_1 (h s : ℝ) : Xtab097N 2 1 h s = 0 := rfl
theorem Xtab2_2 (h s : ℝ) : Xtab097N 2 2 h s = 0 := rfl
theorem Xtab2_3 (h s : ℝ) : Xtab097N 2 3 h s = 0 := rfl
theorem Xtab2_4 (h s : ℝ) : Xtab097N 2 4 h s = 0 := rfl
theorem Xtab2_5 (h s : ℝ) : Xtab097N 2 5 h s = 0 := rfl
theorem Xtab2_6 (h s : ℝ) : Xtab097N 2 6 h s = 0 := rfl
theorem Xtab2_7 (h s : ℝ) : Xtab097N 2 7 h s = 0 := rfl
theorem Xtab2_8 (h s : ℝ) : Xtab097N 2 8 h s = 0 := rfl
theorem Xtab2_9 (h s : ℝ) : Xtab097N 2 9 h s = 0 := rfl
theorem Xtab2_10 (h s : ℝ) : Xtab097N 2 10 h s = 0 := rfl
theorem Xtab2_11 (h s : ℝ) : Xtab097N 2 11 h s = 0 := rfl
theorem Xtab2_12 (h s : ℝ) : Xtab097N 2 12 h s = 0 := rfl
theorem Xtab2_13 (h s : ℝ) : Xtab097N 2 13 h s = 0 := rfl
theorem Xtab2_14 (h s : ℝ) : Xtab097N 2 14 h s = 0 := rfl
theorem Xtab2_15 (h s : ℝ) : Xtab097N 2 15 h s = 0 := rfl
theorem Xtab2_16 (h s : ℝ) : Xtab097N 2 16 h s = 0 := rfl
theorem Xtab2_17 (h s : ℝ) : Xtab097N 2 17 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab2_18 (h s : ℝ) : Xtab097N 2 18 h s = 0 := rfl
theorem Xtab2_19 (h s : ℝ) : Xtab097N 2 19 h s = 0 := rfl
theorem Xtab2_20 (h s : ℝ) : Xtab097N 2 20 h s = 0 := rfl
theorem Xtab2_21 (h s : ℝ) : Xtab097N 2 21 h s = 0 := rfl
theorem Xtab2_22 (h s : ℝ) : Xtab097N 2 22 h s = 0 := rfl
theorem Xtab2_23 (h s : ℝ) : Xtab097N 2 23 h s = h := rfl

theorem X096_eq_Xtab097_row2 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 2 j = Xtab097 t 2 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX2, Xtab2_0, Xtab2_1, Xtab2_2, Xtab2_3, Xtab2_4, Xtab2_5, Xtab2_6, Xtab2_7, Xtab2_8, Xtab2_9, Xtab2_10, Xtab2_11, Xtab2_12, Xtab2_13, Xtab2_14, Xtab2_15, Xtab2_16, Xtab2_17, Xtab2_18, Xtab2_19, Xtab2_20, Xtab2_21, Xtab2_22, Xtab2_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX3 : ((3 : Fin 24) : ℕ) = 3 := rfl
theorem Xtab3_0 (h s : ℝ) : Xtab097N 3 0 h s = 0 := rfl
theorem Xtab3_1 (h s : ℝ) : Xtab097N 3 1 h s = 0 := rfl
theorem Xtab3_2 (h s : ℝ) : Xtab097N 3 2 h s = 0 := rfl
theorem Xtab3_3 (h s : ℝ) : Xtab097N 3 3 h s = 0 := rfl
theorem Xtab3_4 (h s : ℝ) : Xtab097N 3 4 h s = 0 := rfl
theorem Xtab3_5 (h s : ℝ) : Xtab097N 3 5 h s = 0 := rfl
theorem Xtab3_6 (h s : ℝ) : Xtab097N 3 6 h s = -h := rfl
theorem Xtab3_7 (h s : ℝ) : Xtab097N 3 7 h s = 0 := rfl
theorem Xtab3_8 (h s : ℝ) : Xtab097N 3 8 h s = 0 := rfl
theorem Xtab3_9 (h s : ℝ) : Xtab097N 3 9 h s = 0 := rfl
theorem Xtab3_10 (h s : ℝ) : Xtab097N 3 10 h s = 0 := rfl
theorem Xtab3_11 (h s : ℝ) : Xtab097N 3 11 h s = 0 := rfl
theorem Xtab3_12 (h s : ℝ) : Xtab097N 3 12 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab3_13 (h s : ℝ) : Xtab097N 3 13 h s = 0 := rfl
theorem Xtab3_14 (h s : ℝ) : Xtab097N 3 14 h s = 0 := rfl
theorem Xtab3_15 (h s : ℝ) : Xtab097N 3 15 h s = 0 := rfl
theorem Xtab3_16 (h s : ℝ) : Xtab097N 3 16 h s = 0 := rfl
theorem Xtab3_17 (h s : ℝ) : Xtab097N 3 17 h s = 0 := rfl
theorem Xtab3_18 (h s : ℝ) : Xtab097N 3 18 h s = 0 := rfl
theorem Xtab3_19 (h s : ℝ) : Xtab097N 3 19 h s = 0 := rfl
theorem Xtab3_20 (h s : ℝ) : Xtab097N 3 20 h s = 0 := rfl
theorem Xtab3_21 (h s : ℝ) : Xtab097N 3 21 h s = 0 := rfl
theorem Xtab3_22 (h s : ℝ) : Xtab097N 3 22 h s = 0 := rfl
theorem Xtab3_23 (h s : ℝ) : Xtab097N 3 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row3 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 3 j = Xtab097 t 3 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX3, Xtab3_0, Xtab3_1, Xtab3_2, Xtab3_3, Xtab3_4, Xtab3_5, Xtab3_6, Xtab3_7, Xtab3_8, Xtab3_9, Xtab3_10, Xtab3_11, Xtab3_12, Xtab3_13, Xtab3_14, Xtab3_15, Xtab3_16, Xtab3_17, Xtab3_18, Xtab3_19, Xtab3_20, Xtab3_21, Xtab3_22, Xtab3_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWXRows0097
