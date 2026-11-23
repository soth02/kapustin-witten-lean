import SourceCheck096
/- Packet 097, lane B -- ACTUAL Z correspondence, rows [13, 14, 15, 16], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWCoupE097

open KWPhysK2096 KWSparse097

theorem fv13 : ((13 : Fin 24) : ℕ) = 13 := rfl
theorem ztab13_0 (h s : ℝ) : Ztab097N 13 0 h s = 0 := rfl
theorem ztab13_1 (h s : ℝ) : Ztab097N 13 1 h s = 0 := rfl
theorem ztab13_2 (h s : ℝ) : Ztab097N 13 2 h s = 0 := rfl
theorem ztab13_3 (h s : ℝ) : Ztab097N 13 3 h s = 0 := rfl
theorem ztab13_4 (h s : ℝ) : Ztab097N 13 4 h s = -h / s := rfl
theorem ztab13_5 (h s : ℝ) : Ztab097N 13 5 h s = 0 := rfl
theorem ztab13_6 (h s : ℝ) : Ztab097N 13 6 h s = 0 := rfl
theorem ztab13_7 (h s : ℝ) : Ztab097N 13 7 h s = 0 := rfl
theorem ztab13_8 (h s : ℝ) : Ztab097N 13 8 h s = 0 := rfl
theorem ztab13_9 (h s : ℝ) : Ztab097N 13 9 h s = 0 := rfl
theorem ztab13_10 (h s : ℝ) : Ztab097N 13 10 h s = (1 : ℝ) := rfl
theorem ztab13_11 (h s : ℝ) : Ztab097N 13 11 h s = 0 := rfl
theorem ztab13_12 (h s : ℝ) : Ztab097N 13 12 h s = 0 := rfl
theorem ztab13_13 (h s : ℝ) : Ztab097N 13 13 h s = 0 := rfl
theorem ztab13_14 (h s : ℝ) : Ztab097N 13 14 h s = 0 := rfl
theorem ztab13_15 (h s : ℝ) : Ztab097N 13 15 h s = 0 := rfl
theorem ztab13_16 (h s : ℝ) : Ztab097N 13 16 h s = 0 := rfl
theorem ztab13_17 (h s : ℝ) : Ztab097N 13 17 h s = 0 := rfl
theorem ztab13_18 (h s : ℝ) : Ztab097N 13 18 h s = 0 := rfl
theorem ztab13_19 (h s : ℝ) : Ztab097N 13 19 h s = 0 := rfl
theorem ztab13_20 (h s : ℝ) : Ztab097N 13 20 h s = 0 := rfl
theorem ztab13_21 (h s : ℝ) : Ztab097N 13 21 h s = 0 := rfl
theorem ztab13_22 (h s : ℝ) : Ztab097N 13 22 h s = 0 := rfl
theorem ztab13_23 (h s : ℝ) : Ztab097N 13 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row13 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 13 j = Ztab097 t 13 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv13, ztab13_0, ztab13_1, ztab13_2, ztab13_3, ztab13_4, ztab13_5, ztab13_6, ztab13_7, ztab13_8, ztab13_9, ztab13_10, ztab13_11, ztab13_12, ztab13_13, ztab13_14, ztab13_15, ztab13_16, ztab13_17, ztab13_18, ztab13_19, ztab13_20, ztab13_21, ztab13_22, ztab13_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv14 : ((14 : Fin 24) : ℕ) = 14 := rfl
theorem ztab14_0 (h s : ℝ) : Ztab097N 14 0 h s = 0 := rfl
theorem ztab14_1 (h s : ℝ) : Ztab097N 14 1 h s = 0 := rfl
theorem ztab14_2 (h s : ℝ) : Ztab097N 14 2 h s = 0 := rfl
theorem ztab14_3 (h s : ℝ) : Ztab097N 14 3 h s = 0 := rfl
theorem ztab14_4 (h s : ℝ) : Ztab097N 14 4 h s = 0 := rfl
theorem ztab14_5 (h s : ℝ) : Ztab097N 14 5 h s = -h / s := rfl
theorem ztab14_6 (h s : ℝ) : Ztab097N 14 6 h s = 0 := rfl
theorem ztab14_7 (h s : ℝ) : Ztab097N 14 7 h s = 0 := rfl
theorem ztab14_8 (h s : ℝ) : Ztab097N 14 8 h s = 0 := rfl
theorem ztab14_9 (h s : ℝ) : Ztab097N 14 9 h s = 0 := rfl
theorem ztab14_10 (h s : ℝ) : Ztab097N 14 10 h s = 0 := rfl
theorem ztab14_11 (h s : ℝ) : Ztab097N 14 11 h s = (1 : ℝ) := rfl
theorem ztab14_12 (h s : ℝ) : Ztab097N 14 12 h s = 0 := rfl
theorem ztab14_13 (h s : ℝ) : Ztab097N 14 13 h s = 0 := rfl
theorem ztab14_14 (h s : ℝ) : Ztab097N 14 14 h s = 0 := rfl
theorem ztab14_15 (h s : ℝ) : Ztab097N 14 15 h s = 0 := rfl
theorem ztab14_16 (h s : ℝ) : Ztab097N 14 16 h s = 0 := rfl
theorem ztab14_17 (h s : ℝ) : Ztab097N 14 17 h s = 0 := rfl
theorem ztab14_18 (h s : ℝ) : Ztab097N 14 18 h s = 0 := rfl
theorem ztab14_19 (h s : ℝ) : Ztab097N 14 19 h s = 0 := rfl
theorem ztab14_20 (h s : ℝ) : Ztab097N 14 20 h s = 0 := rfl
theorem ztab14_21 (h s : ℝ) : Ztab097N 14 21 h s = 0 := rfl
theorem ztab14_22 (h s : ℝ) : Ztab097N 14 22 h s = 0 := rfl
theorem ztab14_23 (h s : ℝ) : Ztab097N 14 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row14 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 14 j = Ztab097 t 14 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv14, ztab14_0, ztab14_1, ztab14_2, ztab14_3, ztab14_4, ztab14_5, ztab14_6, ztab14_7, ztab14_8, ztab14_9, ztab14_10, ztab14_11, ztab14_12, ztab14_13, ztab14_14, ztab14_15, ztab14_16, ztab14_17, ztab14_18, ztab14_19, ztab14_20, ztab14_21, ztab14_22, ztab14_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv15 : ((15 : Fin 24) : ℕ) = 15 := rfl
theorem ztab15_0 (h s : ℝ) : Ztab097N 15 0 h s = h / s := rfl
theorem ztab15_1 (h s : ℝ) : Ztab097N 15 1 h s = 0 := rfl
theorem ztab15_2 (h s : ℝ) : Ztab097N 15 2 h s = 0 := rfl
theorem ztab15_3 (h s : ℝ) : Ztab097N 15 3 h s = 0 := rfl
theorem ztab15_4 (h s : ℝ) : Ztab097N 15 4 h s = 0 := rfl
theorem ztab15_5 (h s : ℝ) : Ztab097N 15 5 h s = 0 := rfl
theorem ztab15_6 (h s : ℝ) : Ztab097N 15 6 h s = 0 := rfl
theorem ztab15_7 (h s : ℝ) : Ztab097N 15 7 h s = 0 := rfl
theorem ztab15_8 (h s : ℝ) : Ztab097N 15 8 h s = 0 := rfl
theorem ztab15_9 (h s : ℝ) : Ztab097N 15 9 h s = 0 := rfl
theorem ztab15_10 (h s : ℝ) : Ztab097N 15 10 h s = 0 := rfl
theorem ztab15_11 (h s : ℝ) : Ztab097N 15 11 h s = 0 := rfl
theorem ztab15_12 (h s : ℝ) : Ztab097N 15 12 h s = 0 := rfl
theorem ztab15_13 (h s : ℝ) : Ztab097N 15 13 h s = 0 := rfl
theorem ztab15_14 (h s : ℝ) : Ztab097N 15 14 h s = 0 := rfl
theorem ztab15_15 (h s : ℝ) : Ztab097N 15 15 h s = 0 := rfl
theorem ztab15_16 (h s : ℝ) : Ztab097N 15 16 h s = 0 := rfl
theorem ztab15_17 (h s : ℝ) : Ztab097N 15 17 h s = 0 := rfl
theorem ztab15_18 (h s : ℝ) : Ztab097N 15 18 h s = -(1 : ℝ) := rfl
theorem ztab15_19 (h s : ℝ) : Ztab097N 15 19 h s = 0 := rfl
theorem ztab15_20 (h s : ℝ) : Ztab097N 15 20 h s = 0 := rfl
theorem ztab15_21 (h s : ℝ) : Ztab097N 15 21 h s = 0 := rfl
theorem ztab15_22 (h s : ℝ) : Ztab097N 15 22 h s = 0 := rfl
theorem ztab15_23 (h s : ℝ) : Ztab097N 15 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row15 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 15 j = Ztab097 t 15 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv15, ztab15_0, ztab15_1, ztab15_2, ztab15_3, ztab15_4, ztab15_5, ztab15_6, ztab15_7, ztab15_8, ztab15_9, ztab15_10, ztab15_11, ztab15_12, ztab15_13, ztab15_14, ztab15_15, ztab15_16, ztab15_17, ztab15_18, ztab15_19, ztab15_20, ztab15_21, ztab15_22, ztab15_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv16 : ((16 : Fin 24) : ℕ) = 16 := rfl
theorem ztab16_0 (h s : ℝ) : Ztab097N 16 0 h s = 0 := rfl
theorem ztab16_1 (h s : ℝ) : Ztab097N 16 1 h s = h / s := rfl
theorem ztab16_2 (h s : ℝ) : Ztab097N 16 2 h s = 0 := rfl
theorem ztab16_3 (h s : ℝ) : Ztab097N 16 3 h s = 0 := rfl
theorem ztab16_4 (h s : ℝ) : Ztab097N 16 4 h s = 0 := rfl
theorem ztab16_5 (h s : ℝ) : Ztab097N 16 5 h s = 0 := rfl
theorem ztab16_6 (h s : ℝ) : Ztab097N 16 6 h s = 0 := rfl
theorem ztab16_7 (h s : ℝ) : Ztab097N 16 7 h s = 0 := rfl
theorem ztab16_8 (h s : ℝ) : Ztab097N 16 8 h s = 0 := rfl
theorem ztab16_9 (h s : ℝ) : Ztab097N 16 9 h s = 0 := rfl
theorem ztab16_10 (h s : ℝ) : Ztab097N 16 10 h s = 0 := rfl
theorem ztab16_11 (h s : ℝ) : Ztab097N 16 11 h s = 0 := rfl
theorem ztab16_12 (h s : ℝ) : Ztab097N 16 12 h s = 0 := rfl
theorem ztab16_13 (h s : ℝ) : Ztab097N 16 13 h s = 0 := rfl
theorem ztab16_14 (h s : ℝ) : Ztab097N 16 14 h s = 0 := rfl
theorem ztab16_15 (h s : ℝ) : Ztab097N 16 15 h s = 0 := rfl
theorem ztab16_16 (h s : ℝ) : Ztab097N 16 16 h s = 0 := rfl
theorem ztab16_17 (h s : ℝ) : Ztab097N 16 17 h s = 0 := rfl
theorem ztab16_18 (h s : ℝ) : Ztab097N 16 18 h s = 0 := rfl
theorem ztab16_19 (h s : ℝ) : Ztab097N 16 19 h s = -(1 : ℝ) := rfl
theorem ztab16_20 (h s : ℝ) : Ztab097N 16 20 h s = 0 := rfl
theorem ztab16_21 (h s : ℝ) : Ztab097N 16 21 h s = 0 := rfl
theorem ztab16_22 (h s : ℝ) : Ztab097N 16 22 h s = 0 := rfl
theorem ztab16_23 (h s : ℝ) : Ztab097N 16 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row16 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 16 j = Ztab097 t 16 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv16, ztab16_0, ztab16_1, ztab16_2, ztab16_3, ztab16_4, ztab16_5, ztab16_6, ztab16_7, ztab16_8, ztab16_9, ztab16_10, ztab16_11, ztab16_12, ztab16_13, ztab16_14, ztab16_15, ztab16_16, ztab16_17, ztab16_18, ztab16_19, ztab16_20, ztab16_21, ztab16_22, ztab16_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

end KWCoupE097
