import SourceCheck096
/- Packet 097, lane B -- ACTUAL Z correspondence, rows [9, 10, 11, 12], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWCoupD097

open KWPhysK2096 KWSparse097

theorem fv9 : ((9 : Fin 24) : ℕ) = 9 := rfl
theorem ztab9_0 (h s : ℝ) : Ztab097N 9 0 h s = 0 := rfl
theorem ztab9_1 (h s : ℝ) : Ztab097N 9 1 h s = 0 := rfl
theorem ztab9_2 (h s : ℝ) : Ztab097N 9 2 h s = 0 := rfl
theorem ztab9_3 (h s : ℝ) : Ztab097N 9 3 h s = 0 := rfl
theorem ztab9_4 (h s : ℝ) : Ztab097N 9 4 h s = 0 := rfl
theorem ztab9_5 (h s : ℝ) : Ztab097N 9 5 h s = 0 := rfl
theorem ztab9_6 (h s : ℝ) : Ztab097N 9 6 h s = -h / s := rfl
theorem ztab9_7 (h s : ℝ) : Ztab097N 9 7 h s = 0 := rfl
theorem ztab9_8 (h s : ℝ) : Ztab097N 9 8 h s = 0 := rfl
theorem ztab9_9 (h s : ℝ) : Ztab097N 9 9 h s = 0 := rfl
theorem ztab9_10 (h s : ℝ) : Ztab097N 9 10 h s = 0 := rfl
theorem ztab9_11 (h s : ℝ) : Ztab097N 9 11 h s = 0 := rfl
theorem ztab9_12 (h s : ℝ) : Ztab097N 9 12 h s = -(1 : ℝ) := rfl
theorem ztab9_13 (h s : ℝ) : Ztab097N 9 13 h s = 0 := rfl
theorem ztab9_14 (h s : ℝ) : Ztab097N 9 14 h s = 0 := rfl
theorem ztab9_15 (h s : ℝ) : Ztab097N 9 15 h s = 0 := rfl
theorem ztab9_16 (h s : ℝ) : Ztab097N 9 16 h s = 0 := rfl
theorem ztab9_17 (h s : ℝ) : Ztab097N 9 17 h s = 0 := rfl
theorem ztab9_18 (h s : ℝ) : Ztab097N 9 18 h s = 0 := rfl
theorem ztab9_19 (h s : ℝ) : Ztab097N 9 19 h s = 0 := rfl
theorem ztab9_20 (h s : ℝ) : Ztab097N 9 20 h s = 0 := rfl
theorem ztab9_21 (h s : ℝ) : Ztab097N 9 21 h s = 0 := rfl
theorem ztab9_22 (h s : ℝ) : Ztab097N 9 22 h s = 0 := rfl
theorem ztab9_23 (h s : ℝ) : Ztab097N 9 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row9 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 9 j = Ztab097 t 9 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv9, ztab9_0, ztab9_1, ztab9_2, ztab9_3, ztab9_4, ztab9_5, ztab9_6, ztab9_7, ztab9_8, ztab9_9, ztab9_10, ztab9_11, ztab9_12, ztab9_13, ztab9_14, ztab9_15, ztab9_16, ztab9_17, ztab9_18, ztab9_19, ztab9_20, ztab9_21, ztab9_22, ztab9_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv10 : ((10 : Fin 24) : ℕ) = 10 := rfl
theorem ztab10_0 (h s : ℝ) : Ztab097N 10 0 h s = 0 := rfl
theorem ztab10_1 (h s : ℝ) : Ztab097N 10 1 h s = 0 := rfl
theorem ztab10_2 (h s : ℝ) : Ztab097N 10 2 h s = 0 := rfl
theorem ztab10_3 (h s : ℝ) : Ztab097N 10 3 h s = 0 := rfl
theorem ztab10_4 (h s : ℝ) : Ztab097N 10 4 h s = 0 := rfl
theorem ztab10_5 (h s : ℝ) : Ztab097N 10 5 h s = 0 := rfl
theorem ztab10_6 (h s : ℝ) : Ztab097N 10 6 h s = 0 := rfl
theorem ztab10_7 (h s : ℝ) : Ztab097N 10 7 h s = -h / s := rfl
theorem ztab10_8 (h s : ℝ) : Ztab097N 10 8 h s = 0 := rfl
theorem ztab10_9 (h s : ℝ) : Ztab097N 10 9 h s = 0 := rfl
theorem ztab10_10 (h s : ℝ) : Ztab097N 10 10 h s = 0 := rfl
theorem ztab10_11 (h s : ℝ) : Ztab097N 10 11 h s = 0 := rfl
theorem ztab10_12 (h s : ℝ) : Ztab097N 10 12 h s = 0 := rfl
theorem ztab10_13 (h s : ℝ) : Ztab097N 10 13 h s = -(1 : ℝ) := rfl
theorem ztab10_14 (h s : ℝ) : Ztab097N 10 14 h s = 0 := rfl
theorem ztab10_15 (h s : ℝ) : Ztab097N 10 15 h s = 0 := rfl
theorem ztab10_16 (h s : ℝ) : Ztab097N 10 16 h s = 0 := rfl
theorem ztab10_17 (h s : ℝ) : Ztab097N 10 17 h s = 0 := rfl
theorem ztab10_18 (h s : ℝ) : Ztab097N 10 18 h s = 0 := rfl
theorem ztab10_19 (h s : ℝ) : Ztab097N 10 19 h s = 0 := rfl
theorem ztab10_20 (h s : ℝ) : Ztab097N 10 20 h s = 0 := rfl
theorem ztab10_21 (h s : ℝ) : Ztab097N 10 21 h s = 0 := rfl
theorem ztab10_22 (h s : ℝ) : Ztab097N 10 22 h s = 0 := rfl
theorem ztab10_23 (h s : ℝ) : Ztab097N 10 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row10 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 10 j = Ztab097 t 10 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv10, ztab10_0, ztab10_1, ztab10_2, ztab10_3, ztab10_4, ztab10_5, ztab10_6, ztab10_7, ztab10_8, ztab10_9, ztab10_10, ztab10_11, ztab10_12, ztab10_13, ztab10_14, ztab10_15, ztab10_16, ztab10_17, ztab10_18, ztab10_19, ztab10_20, ztab10_21, ztab10_22, ztab10_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv11 : ((11 : Fin 24) : ℕ) = 11 := rfl
theorem ztab11_0 (h s : ℝ) : Ztab097N 11 0 h s = 0 := rfl
theorem ztab11_1 (h s : ℝ) : Ztab097N 11 1 h s = 0 := rfl
theorem ztab11_2 (h s : ℝ) : Ztab097N 11 2 h s = 0 := rfl
theorem ztab11_3 (h s : ℝ) : Ztab097N 11 3 h s = 0 := rfl
theorem ztab11_4 (h s : ℝ) : Ztab097N 11 4 h s = 0 := rfl
theorem ztab11_5 (h s : ℝ) : Ztab097N 11 5 h s = 0 := rfl
theorem ztab11_6 (h s : ℝ) : Ztab097N 11 6 h s = 0 := rfl
theorem ztab11_7 (h s : ℝ) : Ztab097N 11 7 h s = 0 := rfl
theorem ztab11_8 (h s : ℝ) : Ztab097N 11 8 h s = -h / s := rfl
theorem ztab11_9 (h s : ℝ) : Ztab097N 11 9 h s = 0 := rfl
theorem ztab11_10 (h s : ℝ) : Ztab097N 11 10 h s = 0 := rfl
theorem ztab11_11 (h s : ℝ) : Ztab097N 11 11 h s = 0 := rfl
theorem ztab11_12 (h s : ℝ) : Ztab097N 11 12 h s = 0 := rfl
theorem ztab11_13 (h s : ℝ) : Ztab097N 11 13 h s = 0 := rfl
theorem ztab11_14 (h s : ℝ) : Ztab097N 11 14 h s = -(1 : ℝ) := rfl
theorem ztab11_15 (h s : ℝ) : Ztab097N 11 15 h s = 0 := rfl
theorem ztab11_16 (h s : ℝ) : Ztab097N 11 16 h s = 0 := rfl
theorem ztab11_17 (h s : ℝ) : Ztab097N 11 17 h s = 0 := rfl
theorem ztab11_18 (h s : ℝ) : Ztab097N 11 18 h s = 0 := rfl
theorem ztab11_19 (h s : ℝ) : Ztab097N 11 19 h s = 0 := rfl
theorem ztab11_20 (h s : ℝ) : Ztab097N 11 20 h s = 0 := rfl
theorem ztab11_21 (h s : ℝ) : Ztab097N 11 21 h s = 0 := rfl
theorem ztab11_22 (h s : ℝ) : Ztab097N 11 22 h s = 0 := rfl
theorem ztab11_23 (h s : ℝ) : Ztab097N 11 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row11 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 11 j = Ztab097 t 11 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv11, ztab11_0, ztab11_1, ztab11_2, ztab11_3, ztab11_4, ztab11_5, ztab11_6, ztab11_7, ztab11_8, ztab11_9, ztab11_10, ztab11_11, ztab11_12, ztab11_13, ztab11_14, ztab11_15, ztab11_16, ztab11_17, ztab11_18, ztab11_19, ztab11_20, ztab11_21, ztab11_22, ztab11_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv12 : ((12 : Fin 24) : ℕ) = 12 := rfl
theorem ztab12_0 (h s : ℝ) : Ztab097N 12 0 h s = 0 := rfl
theorem ztab12_1 (h s : ℝ) : Ztab097N 12 1 h s = 0 := rfl
theorem ztab12_2 (h s : ℝ) : Ztab097N 12 2 h s = 0 := rfl
theorem ztab12_3 (h s : ℝ) : Ztab097N 12 3 h s = -h / s := rfl
theorem ztab12_4 (h s : ℝ) : Ztab097N 12 4 h s = 0 := rfl
theorem ztab12_5 (h s : ℝ) : Ztab097N 12 5 h s = 0 := rfl
theorem ztab12_6 (h s : ℝ) : Ztab097N 12 6 h s = 0 := rfl
theorem ztab12_7 (h s : ℝ) : Ztab097N 12 7 h s = 0 := rfl
theorem ztab12_8 (h s : ℝ) : Ztab097N 12 8 h s = 0 := rfl
theorem ztab12_9 (h s : ℝ) : Ztab097N 12 9 h s = (1 : ℝ) := rfl
theorem ztab12_10 (h s : ℝ) : Ztab097N 12 10 h s = 0 := rfl
theorem ztab12_11 (h s : ℝ) : Ztab097N 12 11 h s = 0 := rfl
theorem ztab12_12 (h s : ℝ) : Ztab097N 12 12 h s = 0 := rfl
theorem ztab12_13 (h s : ℝ) : Ztab097N 12 13 h s = 0 := rfl
theorem ztab12_14 (h s : ℝ) : Ztab097N 12 14 h s = 0 := rfl
theorem ztab12_15 (h s : ℝ) : Ztab097N 12 15 h s = 0 := rfl
theorem ztab12_16 (h s : ℝ) : Ztab097N 12 16 h s = 0 := rfl
theorem ztab12_17 (h s : ℝ) : Ztab097N 12 17 h s = 0 := rfl
theorem ztab12_18 (h s : ℝ) : Ztab097N 12 18 h s = 0 := rfl
theorem ztab12_19 (h s : ℝ) : Ztab097N 12 19 h s = 0 := rfl
theorem ztab12_20 (h s : ℝ) : Ztab097N 12 20 h s = 0 := rfl
theorem ztab12_21 (h s : ℝ) : Ztab097N 12 21 h s = 0 := rfl
theorem ztab12_22 (h s : ℝ) : Ztab097N 12 22 h s = 0 := rfl
theorem ztab12_23 (h s : ℝ) : Ztab097N 12 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row12 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 12 j = Ztab097 t 12 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv12, ztab12_0, ztab12_1, ztab12_2, ztab12_3, ztab12_4, ztab12_5, ztab12_6, ztab12_7, ztab12_8, ztab12_9, ztab12_10, ztab12_11, ztab12_12, ztab12_13, ztab12_14, ztab12_15, ztab12_16, ztab12_17, ztab12_18, ztab12_19, ztab12_20, ztab12_21, ztab12_22, ztab12_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

end KWCoupD097
