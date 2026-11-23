import SourceCheck096
/- Packet 097, lane B -- ACTUAL Z correspondence, rows [5, 6, 7, 8], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWCoupC097

open KWPhysK2096 KWSparse097

theorem fv5 : ((5 : Fin 24) : ℕ) = 5 := rfl
theorem ztab5_0 (h s : ℝ) : Ztab097N 5 0 h s = 0 := rfl
theorem ztab5_1 (h s : ℝ) : Ztab097N 5 1 h s = 0 := rfl
theorem ztab5_2 (h s : ℝ) : Ztab097N 5 2 h s = 0 := rfl
theorem ztab5_3 (h s : ℝ) : Ztab097N 5 3 h s = 0 := rfl
theorem ztab5_4 (h s : ℝ) : Ztab097N 5 4 h s = 0 := rfl
theorem ztab5_5 (h s : ℝ) : Ztab097N 5 5 h s = 0 := rfl
theorem ztab5_6 (h s : ℝ) : Ztab097N 5 6 h s = 0 := rfl
theorem ztab5_7 (h s : ℝ) : Ztab097N 5 7 h s = 0 := rfl
theorem ztab5_8 (h s : ℝ) : Ztab097N 5 8 h s = -(1 : ℝ) := rfl
theorem ztab5_9 (h s : ℝ) : Ztab097N 5 9 h s = 0 := rfl
theorem ztab5_10 (h s : ℝ) : Ztab097N 5 10 h s = 0 := rfl
theorem ztab5_11 (h s : ℝ) : Ztab097N 5 11 h s = 0 := rfl
theorem ztab5_12 (h s : ℝ) : Ztab097N 5 12 h s = 0 := rfl
theorem ztab5_13 (h s : ℝ) : Ztab097N 5 13 h s = 0 := rfl
theorem ztab5_14 (h s : ℝ) : Ztab097N 5 14 h s = h / s := rfl
theorem ztab5_15 (h s : ℝ) : Ztab097N 5 15 h s = 0 := rfl
theorem ztab5_16 (h s : ℝ) : Ztab097N 5 16 h s = 0 := rfl
theorem ztab5_17 (h s : ℝ) : Ztab097N 5 17 h s = 0 := rfl
theorem ztab5_18 (h s : ℝ) : Ztab097N 5 18 h s = 0 := rfl
theorem ztab5_19 (h s : ℝ) : Ztab097N 5 19 h s = 0 := rfl
theorem ztab5_20 (h s : ℝ) : Ztab097N 5 20 h s = 0 := rfl
theorem ztab5_21 (h s : ℝ) : Ztab097N 5 21 h s = 0 := rfl
theorem ztab5_22 (h s : ℝ) : Ztab097N 5 22 h s = 0 := rfl
theorem ztab5_23 (h s : ℝ) : Ztab097N 5 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row5 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 5 j = Ztab097 t 5 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv5, ztab5_0, ztab5_1, ztab5_2, ztab5_3, ztab5_4, ztab5_5, ztab5_6, ztab5_7, ztab5_8, ztab5_9, ztab5_10, ztab5_11, ztab5_12, ztab5_13, ztab5_14, ztab5_15, ztab5_16, ztab5_17, ztab5_18, ztab5_19, ztab5_20, ztab5_21, ztab5_22, ztab5_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv6 : ((6 : Fin 24) : ℕ) = 6 := rfl
theorem ztab6_0 (h s : ℝ) : Ztab097N 6 0 h s = 0 := rfl
theorem ztab6_1 (h s : ℝ) : Ztab097N 6 1 h s = 0 := rfl
theorem ztab6_2 (h s : ℝ) : Ztab097N 6 2 h s = 0 := rfl
theorem ztab6_3 (h s : ℝ) : Ztab097N 6 3 h s = (1 : ℝ) := rfl
theorem ztab6_4 (h s : ℝ) : Ztab097N 6 4 h s = 0 := rfl
theorem ztab6_5 (h s : ℝ) : Ztab097N 6 5 h s = 0 := rfl
theorem ztab6_6 (h s : ℝ) : Ztab097N 6 6 h s = 0 := rfl
theorem ztab6_7 (h s : ℝ) : Ztab097N 6 7 h s = 0 := rfl
theorem ztab6_8 (h s : ℝ) : Ztab097N 6 8 h s = 0 := rfl
theorem ztab6_9 (h s : ℝ) : Ztab097N 6 9 h s = h / s := rfl
theorem ztab6_10 (h s : ℝ) : Ztab097N 6 10 h s = 0 := rfl
theorem ztab6_11 (h s : ℝ) : Ztab097N 6 11 h s = 0 := rfl
theorem ztab6_12 (h s : ℝ) : Ztab097N 6 12 h s = 0 := rfl
theorem ztab6_13 (h s : ℝ) : Ztab097N 6 13 h s = 0 := rfl
theorem ztab6_14 (h s : ℝ) : Ztab097N 6 14 h s = 0 := rfl
theorem ztab6_15 (h s : ℝ) : Ztab097N 6 15 h s = 0 := rfl
theorem ztab6_16 (h s : ℝ) : Ztab097N 6 16 h s = 0 := rfl
theorem ztab6_17 (h s : ℝ) : Ztab097N 6 17 h s = 0 := rfl
theorem ztab6_18 (h s : ℝ) : Ztab097N 6 18 h s = 0 := rfl
theorem ztab6_19 (h s : ℝ) : Ztab097N 6 19 h s = 0 := rfl
theorem ztab6_20 (h s : ℝ) : Ztab097N 6 20 h s = 0 := rfl
theorem ztab6_21 (h s : ℝ) : Ztab097N 6 21 h s = 0 := rfl
theorem ztab6_22 (h s : ℝ) : Ztab097N 6 22 h s = 0 := rfl
theorem ztab6_23 (h s : ℝ) : Ztab097N 6 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row6 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 6 j = Ztab097 t 6 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv6, ztab6_0, ztab6_1, ztab6_2, ztab6_3, ztab6_4, ztab6_5, ztab6_6, ztab6_7, ztab6_8, ztab6_9, ztab6_10, ztab6_11, ztab6_12, ztab6_13, ztab6_14, ztab6_15, ztab6_16, ztab6_17, ztab6_18, ztab6_19, ztab6_20, ztab6_21, ztab6_22, ztab6_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv7 : ((7 : Fin 24) : ℕ) = 7 := rfl
theorem ztab7_0 (h s : ℝ) : Ztab097N 7 0 h s = 0 := rfl
theorem ztab7_1 (h s : ℝ) : Ztab097N 7 1 h s = 0 := rfl
theorem ztab7_2 (h s : ℝ) : Ztab097N 7 2 h s = 0 := rfl
theorem ztab7_3 (h s : ℝ) : Ztab097N 7 3 h s = 0 := rfl
theorem ztab7_4 (h s : ℝ) : Ztab097N 7 4 h s = (1 : ℝ) := rfl
theorem ztab7_5 (h s : ℝ) : Ztab097N 7 5 h s = 0 := rfl
theorem ztab7_6 (h s : ℝ) : Ztab097N 7 6 h s = 0 := rfl
theorem ztab7_7 (h s : ℝ) : Ztab097N 7 7 h s = 0 := rfl
theorem ztab7_8 (h s : ℝ) : Ztab097N 7 8 h s = 0 := rfl
theorem ztab7_9 (h s : ℝ) : Ztab097N 7 9 h s = 0 := rfl
theorem ztab7_10 (h s : ℝ) : Ztab097N 7 10 h s = h / s := rfl
theorem ztab7_11 (h s : ℝ) : Ztab097N 7 11 h s = 0 := rfl
theorem ztab7_12 (h s : ℝ) : Ztab097N 7 12 h s = 0 := rfl
theorem ztab7_13 (h s : ℝ) : Ztab097N 7 13 h s = 0 := rfl
theorem ztab7_14 (h s : ℝ) : Ztab097N 7 14 h s = 0 := rfl
theorem ztab7_15 (h s : ℝ) : Ztab097N 7 15 h s = 0 := rfl
theorem ztab7_16 (h s : ℝ) : Ztab097N 7 16 h s = 0 := rfl
theorem ztab7_17 (h s : ℝ) : Ztab097N 7 17 h s = 0 := rfl
theorem ztab7_18 (h s : ℝ) : Ztab097N 7 18 h s = 0 := rfl
theorem ztab7_19 (h s : ℝ) : Ztab097N 7 19 h s = 0 := rfl
theorem ztab7_20 (h s : ℝ) : Ztab097N 7 20 h s = 0 := rfl
theorem ztab7_21 (h s : ℝ) : Ztab097N 7 21 h s = 0 := rfl
theorem ztab7_22 (h s : ℝ) : Ztab097N 7 22 h s = 0 := rfl
theorem ztab7_23 (h s : ℝ) : Ztab097N 7 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row7 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 7 j = Ztab097 t 7 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv7, ztab7_0, ztab7_1, ztab7_2, ztab7_3, ztab7_4, ztab7_5, ztab7_6, ztab7_7, ztab7_8, ztab7_9, ztab7_10, ztab7_11, ztab7_12, ztab7_13, ztab7_14, ztab7_15, ztab7_16, ztab7_17, ztab7_18, ztab7_19, ztab7_20, ztab7_21, ztab7_22, ztab7_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv8 : ((8 : Fin 24) : ℕ) = 8 := rfl
theorem ztab8_0 (h s : ℝ) : Ztab097N 8 0 h s = 0 := rfl
theorem ztab8_1 (h s : ℝ) : Ztab097N 8 1 h s = 0 := rfl
theorem ztab8_2 (h s : ℝ) : Ztab097N 8 2 h s = 0 := rfl
theorem ztab8_3 (h s : ℝ) : Ztab097N 8 3 h s = 0 := rfl
theorem ztab8_4 (h s : ℝ) : Ztab097N 8 4 h s = 0 := rfl
theorem ztab8_5 (h s : ℝ) : Ztab097N 8 5 h s = (1 : ℝ) := rfl
theorem ztab8_6 (h s : ℝ) : Ztab097N 8 6 h s = 0 := rfl
theorem ztab8_7 (h s : ℝ) : Ztab097N 8 7 h s = 0 := rfl
theorem ztab8_8 (h s : ℝ) : Ztab097N 8 8 h s = 0 := rfl
theorem ztab8_9 (h s : ℝ) : Ztab097N 8 9 h s = 0 := rfl
theorem ztab8_10 (h s : ℝ) : Ztab097N 8 10 h s = 0 := rfl
theorem ztab8_11 (h s : ℝ) : Ztab097N 8 11 h s = h / s := rfl
theorem ztab8_12 (h s : ℝ) : Ztab097N 8 12 h s = 0 := rfl
theorem ztab8_13 (h s : ℝ) : Ztab097N 8 13 h s = 0 := rfl
theorem ztab8_14 (h s : ℝ) : Ztab097N 8 14 h s = 0 := rfl
theorem ztab8_15 (h s : ℝ) : Ztab097N 8 15 h s = 0 := rfl
theorem ztab8_16 (h s : ℝ) : Ztab097N 8 16 h s = 0 := rfl
theorem ztab8_17 (h s : ℝ) : Ztab097N 8 17 h s = 0 := rfl
theorem ztab8_18 (h s : ℝ) : Ztab097N 8 18 h s = 0 := rfl
theorem ztab8_19 (h s : ℝ) : Ztab097N 8 19 h s = 0 := rfl
theorem ztab8_20 (h s : ℝ) : Ztab097N 8 20 h s = 0 := rfl
theorem ztab8_21 (h s : ℝ) : Ztab097N 8 21 h s = 0 := rfl
theorem ztab8_22 (h s : ℝ) : Ztab097N 8 22 h s = 0 := rfl
theorem ztab8_23 (h s : ℝ) : Ztab097N 8 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row8 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 8 j = Ztab097 t 8 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv8, ztab8_0, ztab8_1, ztab8_2, ztab8_3, ztab8_4, ztab8_5, ztab8_6, ztab8_7, ztab8_8, ztab8_9, ztab8_10, ztab8_11, ztab8_12, ztab8_13, ztab8_14, ztab8_15, ztab8_16, ztab8_17, ztab8_18, ztab8_19, ztab8_20, ztab8_21, ztab8_22, ztab8_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

end KWCoupC097
