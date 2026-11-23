import SourceCheck096
/- Packet 097, lane B -- ACTUAL Z correspondence, rows [21, 22, 23], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWCoupG097

open KWPhysK2096 KWSparse097

theorem fv21 : ((21 : Fin 24) : ℕ) = 21 := rfl
theorem ztab21_0 (h s : ℝ) : Ztab097N 21 0 h s = -(1 : ℝ) := rfl
theorem ztab21_1 (h s : ℝ) : Ztab097N 21 1 h s = 0 := rfl
theorem ztab21_2 (h s : ℝ) : Ztab097N 21 2 h s = 0 := rfl
theorem ztab21_3 (h s : ℝ) : Ztab097N 21 3 h s = 0 := rfl
theorem ztab21_4 (h s : ℝ) : Ztab097N 21 4 h s = 0 := rfl
theorem ztab21_5 (h s : ℝ) : Ztab097N 21 5 h s = 0 := rfl
theorem ztab21_6 (h s : ℝ) : Ztab097N 21 6 h s = 0 := rfl
theorem ztab21_7 (h s : ℝ) : Ztab097N 21 7 h s = 0 := rfl
theorem ztab21_8 (h s : ℝ) : Ztab097N 21 8 h s = 0 := rfl
theorem ztab21_9 (h s : ℝ) : Ztab097N 21 9 h s = 0 := rfl
theorem ztab21_10 (h s : ℝ) : Ztab097N 21 10 h s = 0 := rfl
theorem ztab21_11 (h s : ℝ) : Ztab097N 21 11 h s = 0 := rfl
theorem ztab21_12 (h s : ℝ) : Ztab097N 21 12 h s = 0 := rfl
theorem ztab21_13 (h s : ℝ) : Ztab097N 21 13 h s = 0 := rfl
theorem ztab21_14 (h s : ℝ) : Ztab097N 21 14 h s = 0 := rfl
theorem ztab21_15 (h s : ℝ) : Ztab097N 21 15 h s = 0 := rfl
theorem ztab21_16 (h s : ℝ) : Ztab097N 21 16 h s = 0 := rfl
theorem ztab21_17 (h s : ℝ) : Ztab097N 21 17 h s = 0 := rfl
theorem ztab21_18 (h s : ℝ) : Ztab097N 21 18 h s = -h / s := rfl
theorem ztab21_19 (h s : ℝ) : Ztab097N 21 19 h s = 0 := rfl
theorem ztab21_20 (h s : ℝ) : Ztab097N 21 20 h s = 0 := rfl
theorem ztab21_21 (h s : ℝ) : Ztab097N 21 21 h s = 0 := rfl
theorem ztab21_22 (h s : ℝ) : Ztab097N 21 22 h s = 0 := rfl
theorem ztab21_23 (h s : ℝ) : Ztab097N 21 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row21 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 21 j = Ztab097 t 21 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv21, ztab21_0, ztab21_1, ztab21_2, ztab21_3, ztab21_4, ztab21_5, ztab21_6, ztab21_7, ztab21_8, ztab21_9, ztab21_10, ztab21_11, ztab21_12, ztab21_13, ztab21_14, ztab21_15, ztab21_16, ztab21_17, ztab21_18, ztab21_19, ztab21_20, ztab21_21, ztab21_22, ztab21_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv22 : ((22 : Fin 24) : ℕ) = 22 := rfl
theorem ztab22_0 (h s : ℝ) : Ztab097N 22 0 h s = 0 := rfl
theorem ztab22_1 (h s : ℝ) : Ztab097N 22 1 h s = -(1 : ℝ) := rfl
theorem ztab22_2 (h s : ℝ) : Ztab097N 22 2 h s = 0 := rfl
theorem ztab22_3 (h s : ℝ) : Ztab097N 22 3 h s = 0 := rfl
theorem ztab22_4 (h s : ℝ) : Ztab097N 22 4 h s = 0 := rfl
theorem ztab22_5 (h s : ℝ) : Ztab097N 22 5 h s = 0 := rfl
theorem ztab22_6 (h s : ℝ) : Ztab097N 22 6 h s = 0 := rfl
theorem ztab22_7 (h s : ℝ) : Ztab097N 22 7 h s = 0 := rfl
theorem ztab22_8 (h s : ℝ) : Ztab097N 22 8 h s = 0 := rfl
theorem ztab22_9 (h s : ℝ) : Ztab097N 22 9 h s = 0 := rfl
theorem ztab22_10 (h s : ℝ) : Ztab097N 22 10 h s = 0 := rfl
theorem ztab22_11 (h s : ℝ) : Ztab097N 22 11 h s = 0 := rfl
theorem ztab22_12 (h s : ℝ) : Ztab097N 22 12 h s = 0 := rfl
theorem ztab22_13 (h s : ℝ) : Ztab097N 22 13 h s = 0 := rfl
theorem ztab22_14 (h s : ℝ) : Ztab097N 22 14 h s = 0 := rfl
theorem ztab22_15 (h s : ℝ) : Ztab097N 22 15 h s = 0 := rfl
theorem ztab22_16 (h s : ℝ) : Ztab097N 22 16 h s = 0 := rfl
theorem ztab22_17 (h s : ℝ) : Ztab097N 22 17 h s = 0 := rfl
theorem ztab22_18 (h s : ℝ) : Ztab097N 22 18 h s = 0 := rfl
theorem ztab22_19 (h s : ℝ) : Ztab097N 22 19 h s = -h / s := rfl
theorem ztab22_20 (h s : ℝ) : Ztab097N 22 20 h s = 0 := rfl
theorem ztab22_21 (h s : ℝ) : Ztab097N 22 21 h s = 0 := rfl
theorem ztab22_22 (h s : ℝ) : Ztab097N 22 22 h s = 0 := rfl
theorem ztab22_23 (h s : ℝ) : Ztab097N 22 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row22 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 22 j = Ztab097 t 22 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv22, ztab22_0, ztab22_1, ztab22_2, ztab22_3, ztab22_4, ztab22_5, ztab22_6, ztab22_7, ztab22_8, ztab22_9, ztab22_10, ztab22_11, ztab22_12, ztab22_13, ztab22_14, ztab22_15, ztab22_16, ztab22_17, ztab22_18, ztab22_19, ztab22_20, ztab22_21, ztab22_22, ztab22_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv23 : ((23 : Fin 24) : ℕ) = 23 := rfl
theorem ztab23_0 (h s : ℝ) : Ztab097N 23 0 h s = 0 := rfl
theorem ztab23_1 (h s : ℝ) : Ztab097N 23 1 h s = 0 := rfl
theorem ztab23_2 (h s : ℝ) : Ztab097N 23 2 h s = -(1 : ℝ) := rfl
theorem ztab23_3 (h s : ℝ) : Ztab097N 23 3 h s = 0 := rfl
theorem ztab23_4 (h s : ℝ) : Ztab097N 23 4 h s = 0 := rfl
theorem ztab23_5 (h s : ℝ) : Ztab097N 23 5 h s = 0 := rfl
theorem ztab23_6 (h s : ℝ) : Ztab097N 23 6 h s = 0 := rfl
theorem ztab23_7 (h s : ℝ) : Ztab097N 23 7 h s = 0 := rfl
theorem ztab23_8 (h s : ℝ) : Ztab097N 23 8 h s = 0 := rfl
theorem ztab23_9 (h s : ℝ) : Ztab097N 23 9 h s = 0 := rfl
theorem ztab23_10 (h s : ℝ) : Ztab097N 23 10 h s = 0 := rfl
theorem ztab23_11 (h s : ℝ) : Ztab097N 23 11 h s = 0 := rfl
theorem ztab23_12 (h s : ℝ) : Ztab097N 23 12 h s = 0 := rfl
theorem ztab23_13 (h s : ℝ) : Ztab097N 23 13 h s = 0 := rfl
theorem ztab23_14 (h s : ℝ) : Ztab097N 23 14 h s = 0 := rfl
theorem ztab23_15 (h s : ℝ) : Ztab097N 23 15 h s = 0 := rfl
theorem ztab23_16 (h s : ℝ) : Ztab097N 23 16 h s = 0 := rfl
theorem ztab23_17 (h s : ℝ) : Ztab097N 23 17 h s = 0 := rfl
theorem ztab23_18 (h s : ℝ) : Ztab097N 23 18 h s = 0 := rfl
theorem ztab23_19 (h s : ℝ) : Ztab097N 23 19 h s = 0 := rfl
theorem ztab23_20 (h s : ℝ) : Ztab097N 23 20 h s = -h / s := rfl
theorem ztab23_21 (h s : ℝ) : Ztab097N 23 21 h s = 0 := rfl
theorem ztab23_22 (h s : ℝ) : Ztab097N 23 22 h s = 0 := rfl
theorem ztab23_23 (h s : ℝ) : Ztab097N 23 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row23 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 23 j = Ztab097 t 23 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv23, ztab23_0, ztab23_1, ztab23_2, ztab23_3, ztab23_4, ztab23_5, ztab23_6, ztab23_7, ztab23_8, ztab23_9, ztab23_10, ztab23_11, ztab23_12, ztab23_13, ztab23_14, ztab23_15, ztab23_16, ztab23_17, ztab23_18, ztab23_19, ztab23_20, ztab23_21, ztab23_22, ztab23_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

end KWCoupG097
