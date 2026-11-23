import SourceCheck096
/- Packet 097, lane B -- ACTUAL Z correspondence, rows [1, 2, 3, 4], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWCoupB097

open KWPhysK2096 KWSparse097

theorem fv1 : ((1 : Fin 24) : ℕ) = 1 := rfl
theorem ztab1_0 (h s : ℝ) : Ztab097N 1 0 h s = 0 := rfl
theorem ztab1_1 (h s : ℝ) : Ztab097N 1 1 h s = 0 := rfl
theorem ztab1_2 (h s : ℝ) : Ztab097N 1 2 h s = 0 := rfl
theorem ztab1_3 (h s : ℝ) : Ztab097N 1 3 h s = 0 := rfl
theorem ztab1_4 (h s : ℝ) : Ztab097N 1 4 h s = 0 := rfl
theorem ztab1_5 (h s : ℝ) : Ztab097N 1 5 h s = 0 := rfl
theorem ztab1_6 (h s : ℝ) : Ztab097N 1 6 h s = 0 := rfl
theorem ztab1_7 (h s : ℝ) : Ztab097N 1 7 h s = 0 := rfl
theorem ztab1_8 (h s : ℝ) : Ztab097N 1 8 h s = 0 := rfl
theorem ztab1_9 (h s : ℝ) : Ztab097N 1 9 h s = 0 := rfl
theorem ztab1_10 (h s : ℝ) : Ztab097N 1 10 h s = 0 := rfl
theorem ztab1_11 (h s : ℝ) : Ztab097N 1 11 h s = 0 := rfl
theorem ztab1_12 (h s : ℝ) : Ztab097N 1 12 h s = 0 := rfl
theorem ztab1_13 (h s : ℝ) : Ztab097N 1 13 h s = 0 := rfl
theorem ztab1_14 (h s : ℝ) : Ztab097N 1 14 h s = 0 := rfl
theorem ztab1_15 (h s : ℝ) : Ztab097N 1 15 h s = 0 := rfl
theorem ztab1_16 (h s : ℝ) : Ztab097N 1 16 h s = -h / s := rfl
theorem ztab1_17 (h s : ℝ) : Ztab097N 1 17 h s = 0 := rfl
theorem ztab1_18 (h s : ℝ) : Ztab097N 1 18 h s = 0 := rfl
theorem ztab1_19 (h s : ℝ) : Ztab097N 1 19 h s = 0 := rfl
theorem ztab1_20 (h s : ℝ) : Ztab097N 1 20 h s = 0 := rfl
theorem ztab1_21 (h s : ℝ) : Ztab097N 1 21 h s = 0 := rfl
theorem ztab1_22 (h s : ℝ) : Ztab097N 1 22 h s = (1 : ℝ) := rfl
theorem ztab1_23 (h s : ℝ) : Ztab097N 1 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row1 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 1 j = Ztab097 t 1 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv1, ztab1_0, ztab1_1, ztab1_2, ztab1_3, ztab1_4, ztab1_5, ztab1_6, ztab1_7, ztab1_8, ztab1_9, ztab1_10, ztab1_11, ztab1_12, ztab1_13, ztab1_14, ztab1_15, ztab1_16, ztab1_17, ztab1_18, ztab1_19, ztab1_20, ztab1_21, ztab1_22, ztab1_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv2 : ((2 : Fin 24) : ℕ) = 2 := rfl
theorem ztab2_0 (h s : ℝ) : Ztab097N 2 0 h s = 0 := rfl
theorem ztab2_1 (h s : ℝ) : Ztab097N 2 1 h s = 0 := rfl
theorem ztab2_2 (h s : ℝ) : Ztab097N 2 2 h s = 0 := rfl
theorem ztab2_3 (h s : ℝ) : Ztab097N 2 3 h s = 0 := rfl
theorem ztab2_4 (h s : ℝ) : Ztab097N 2 4 h s = 0 := rfl
theorem ztab2_5 (h s : ℝ) : Ztab097N 2 5 h s = 0 := rfl
theorem ztab2_6 (h s : ℝ) : Ztab097N 2 6 h s = 0 := rfl
theorem ztab2_7 (h s : ℝ) : Ztab097N 2 7 h s = 0 := rfl
theorem ztab2_8 (h s : ℝ) : Ztab097N 2 8 h s = 0 := rfl
theorem ztab2_9 (h s : ℝ) : Ztab097N 2 9 h s = 0 := rfl
theorem ztab2_10 (h s : ℝ) : Ztab097N 2 10 h s = 0 := rfl
theorem ztab2_11 (h s : ℝ) : Ztab097N 2 11 h s = 0 := rfl
theorem ztab2_12 (h s : ℝ) : Ztab097N 2 12 h s = 0 := rfl
theorem ztab2_13 (h s : ℝ) : Ztab097N 2 13 h s = 0 := rfl
theorem ztab2_14 (h s : ℝ) : Ztab097N 2 14 h s = 0 := rfl
theorem ztab2_15 (h s : ℝ) : Ztab097N 2 15 h s = 0 := rfl
theorem ztab2_16 (h s : ℝ) : Ztab097N 2 16 h s = 0 := rfl
theorem ztab2_17 (h s : ℝ) : Ztab097N 2 17 h s = -h / s := rfl
theorem ztab2_18 (h s : ℝ) : Ztab097N 2 18 h s = 0 := rfl
theorem ztab2_19 (h s : ℝ) : Ztab097N 2 19 h s = 0 := rfl
theorem ztab2_20 (h s : ℝ) : Ztab097N 2 20 h s = 0 := rfl
theorem ztab2_21 (h s : ℝ) : Ztab097N 2 21 h s = 0 := rfl
theorem ztab2_22 (h s : ℝ) : Ztab097N 2 22 h s = 0 := rfl
theorem ztab2_23 (h s : ℝ) : Ztab097N 2 23 h s = (1 : ℝ) := rfl

theorem Z096_eq_Ztab097_row2 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 2 j = Ztab097 t 2 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv2, ztab2_0, ztab2_1, ztab2_2, ztab2_3, ztab2_4, ztab2_5, ztab2_6, ztab2_7, ztab2_8, ztab2_9, ztab2_10, ztab2_11, ztab2_12, ztab2_13, ztab2_14, ztab2_15, ztab2_16, ztab2_17, ztab2_18, ztab2_19, ztab2_20, ztab2_21, ztab2_22, ztab2_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv3 : ((3 : Fin 24) : ℕ) = 3 := rfl
theorem ztab3_0 (h s : ℝ) : Ztab097N 3 0 h s = 0 := rfl
theorem ztab3_1 (h s : ℝ) : Ztab097N 3 1 h s = 0 := rfl
theorem ztab3_2 (h s : ℝ) : Ztab097N 3 2 h s = 0 := rfl
theorem ztab3_3 (h s : ℝ) : Ztab097N 3 3 h s = 0 := rfl
theorem ztab3_4 (h s : ℝ) : Ztab097N 3 4 h s = 0 := rfl
theorem ztab3_5 (h s : ℝ) : Ztab097N 3 5 h s = 0 := rfl
theorem ztab3_6 (h s : ℝ) : Ztab097N 3 6 h s = -(1 : ℝ) := rfl
theorem ztab3_7 (h s : ℝ) : Ztab097N 3 7 h s = 0 := rfl
theorem ztab3_8 (h s : ℝ) : Ztab097N 3 8 h s = 0 := rfl
theorem ztab3_9 (h s : ℝ) : Ztab097N 3 9 h s = 0 := rfl
theorem ztab3_10 (h s : ℝ) : Ztab097N 3 10 h s = 0 := rfl
theorem ztab3_11 (h s : ℝ) : Ztab097N 3 11 h s = 0 := rfl
theorem ztab3_12 (h s : ℝ) : Ztab097N 3 12 h s = h / s := rfl
theorem ztab3_13 (h s : ℝ) : Ztab097N 3 13 h s = 0 := rfl
theorem ztab3_14 (h s : ℝ) : Ztab097N 3 14 h s = 0 := rfl
theorem ztab3_15 (h s : ℝ) : Ztab097N 3 15 h s = 0 := rfl
theorem ztab3_16 (h s : ℝ) : Ztab097N 3 16 h s = 0 := rfl
theorem ztab3_17 (h s : ℝ) : Ztab097N 3 17 h s = 0 := rfl
theorem ztab3_18 (h s : ℝ) : Ztab097N 3 18 h s = 0 := rfl
theorem ztab3_19 (h s : ℝ) : Ztab097N 3 19 h s = 0 := rfl
theorem ztab3_20 (h s : ℝ) : Ztab097N 3 20 h s = 0 := rfl
theorem ztab3_21 (h s : ℝ) : Ztab097N 3 21 h s = 0 := rfl
theorem ztab3_22 (h s : ℝ) : Ztab097N 3 22 h s = 0 := rfl
theorem ztab3_23 (h s : ℝ) : Ztab097N 3 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row3 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 3 j = Ztab097 t 3 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv3, ztab3_0, ztab3_1, ztab3_2, ztab3_3, ztab3_4, ztab3_5, ztab3_6, ztab3_7, ztab3_8, ztab3_9, ztab3_10, ztab3_11, ztab3_12, ztab3_13, ztab3_14, ztab3_15, ztab3_16, ztab3_17, ztab3_18, ztab3_19, ztab3_20, ztab3_21, ztab3_22, ztab3_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv4 : ((4 : Fin 24) : ℕ) = 4 := rfl
theorem ztab4_0 (h s : ℝ) : Ztab097N 4 0 h s = 0 := rfl
theorem ztab4_1 (h s : ℝ) : Ztab097N 4 1 h s = 0 := rfl
theorem ztab4_2 (h s : ℝ) : Ztab097N 4 2 h s = 0 := rfl
theorem ztab4_3 (h s : ℝ) : Ztab097N 4 3 h s = 0 := rfl
theorem ztab4_4 (h s : ℝ) : Ztab097N 4 4 h s = 0 := rfl
theorem ztab4_5 (h s : ℝ) : Ztab097N 4 5 h s = 0 := rfl
theorem ztab4_6 (h s : ℝ) : Ztab097N 4 6 h s = 0 := rfl
theorem ztab4_7 (h s : ℝ) : Ztab097N 4 7 h s = -(1 : ℝ) := rfl
theorem ztab4_8 (h s : ℝ) : Ztab097N 4 8 h s = 0 := rfl
theorem ztab4_9 (h s : ℝ) : Ztab097N 4 9 h s = 0 := rfl
theorem ztab4_10 (h s : ℝ) : Ztab097N 4 10 h s = 0 := rfl
theorem ztab4_11 (h s : ℝ) : Ztab097N 4 11 h s = 0 := rfl
theorem ztab4_12 (h s : ℝ) : Ztab097N 4 12 h s = 0 := rfl
theorem ztab4_13 (h s : ℝ) : Ztab097N 4 13 h s = h / s := rfl
theorem ztab4_14 (h s : ℝ) : Ztab097N 4 14 h s = 0 := rfl
theorem ztab4_15 (h s : ℝ) : Ztab097N 4 15 h s = 0 := rfl
theorem ztab4_16 (h s : ℝ) : Ztab097N 4 16 h s = 0 := rfl
theorem ztab4_17 (h s : ℝ) : Ztab097N 4 17 h s = 0 := rfl
theorem ztab4_18 (h s : ℝ) : Ztab097N 4 18 h s = 0 := rfl
theorem ztab4_19 (h s : ℝ) : Ztab097N 4 19 h s = 0 := rfl
theorem ztab4_20 (h s : ℝ) : Ztab097N 4 20 h s = 0 := rfl
theorem ztab4_21 (h s : ℝ) : Ztab097N 4 21 h s = 0 := rfl
theorem ztab4_22 (h s : ℝ) : Ztab097N 4 22 h s = 0 := rfl
theorem ztab4_23 (h s : ℝ) : Ztab097N 4 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row4 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 4 j = Ztab097 t 4 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv4, ztab4_0, ztab4_1, ztab4_2, ztab4_3, ztab4_4, ztab4_5, ztab4_6, ztab4_7, ztab4_8, ztab4_9, ztab4_10, ztab4_11, ztab4_12, ztab4_13, ztab4_14, ztab4_15, ztab4_16, ztab4_17, ztab4_18, ztab4_19, ztab4_20, ztab4_21, ztab4_22, ztab4_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

end KWCoupB097
