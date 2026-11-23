import SourceCheck096
/- Packet 097, lane B -- ACTUAL X correspondence, rows [20, 21, 22, 23], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWXRows5097

open KWPhysK2096 KWSparse097

theorem fvX20 : ((20 : Fin 24) : ℕ) = 20 := rfl
theorem Xtab20_0 (h s : ℝ) : Xtab097N 20 0 h s = 0 := rfl
theorem Xtab20_1 (h s : ℝ) : Xtab097N 20 1 h s = 0 := rfl
theorem Xtab20_2 (h s : ℝ) : Xtab097N 20 2 h s = 0 := rfl
theorem Xtab20_3 (h s : ℝ) : Xtab097N 20 3 h s = 0 := rfl
theorem Xtab20_4 (h s : ℝ) : Xtab097N 20 4 h s = 0 := rfl
theorem Xtab20_5 (h s : ℝ) : Xtab097N 20 5 h s = 0 := rfl
theorem Xtab20_6 (h s : ℝ) : Xtab097N 20 6 h s = 0 := rfl
theorem Xtab20_7 (h s : ℝ) : Xtab097N 20 7 h s = 0 := rfl
theorem Xtab20_8 (h s : ℝ) : Xtab097N 20 8 h s = 0 := rfl
theorem Xtab20_9 (h s : ℝ) : Xtab097N 20 9 h s = 0 := rfl
theorem Xtab20_10 (h s : ℝ) : Xtab097N 20 10 h s = 0 := rfl
theorem Xtab20_11 (h s : ℝ) : Xtab097N 20 11 h s = 0 := rfl
theorem Xtab20_12 (h s : ℝ) : Xtab097N 20 12 h s = 0 := rfl
theorem Xtab20_13 (h s : ℝ) : Xtab097N 20 13 h s = 0 := rfl
theorem Xtab20_14 (h s : ℝ) : Xtab097N 20 14 h s = 0 := rfl
theorem Xtab20_15 (h s : ℝ) : Xtab097N 20 15 h s = 0 := rfl
theorem Xtab20_16 (h s : ℝ) : Xtab097N 20 16 h s = 0 := rfl
theorem Xtab20_17 (h s : ℝ) : Xtab097N 20 17 h s = h := rfl
theorem Xtab20_18 (h s : ℝ) : Xtab097N 20 18 h s = 0 := rfl
theorem Xtab20_19 (h s : ℝ) : Xtab097N 20 19 h s = 0 := rfl
theorem Xtab20_20 (h s : ℝ) : Xtab097N 20 20 h s = 0 := rfl
theorem Xtab20_21 (h s : ℝ) : Xtab097N 20 21 h s = 0 := rfl
theorem Xtab20_22 (h s : ℝ) : Xtab097N 20 22 h s = 0 := rfl
theorem Xtab20_23 (h s : ℝ) : Xtab097N 20 23 h s = h ^ 2 / s - (1 : ℝ) / s := rfl

theorem X096_eq_Xtab097_row20 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 20 j = Xtab097 t 20 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX20, Xtab20_0, Xtab20_1, Xtab20_2, Xtab20_3, Xtab20_4, Xtab20_5, Xtab20_6, Xtab20_7, Xtab20_8, Xtab20_9, Xtab20_10, Xtab20_11, Xtab20_12, Xtab20_13, Xtab20_14, Xtab20_15, Xtab20_16, Xtab20_17, Xtab20_18, Xtab20_19, Xtab20_20, Xtab20_21, Xtab20_22, Xtab20_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX21 : ((21 : Fin 24) : ℕ) = 21 := rfl
theorem Xtab21_0 (h s : ℝ) : Xtab097N 21 0 h s = -h := rfl
theorem Xtab21_1 (h s : ℝ) : Xtab097N 21 1 h s = 0 := rfl
theorem Xtab21_2 (h s : ℝ) : Xtab097N 21 2 h s = 0 := rfl
theorem Xtab21_3 (h s : ℝ) : Xtab097N 21 3 h s = 0 := rfl
theorem Xtab21_4 (h s : ℝ) : Xtab097N 21 4 h s = 0 := rfl
theorem Xtab21_5 (h s : ℝ) : Xtab097N 21 5 h s = 0 := rfl
theorem Xtab21_6 (h s : ℝ) : Xtab097N 21 6 h s = 0 := rfl
theorem Xtab21_7 (h s : ℝ) : Xtab097N 21 7 h s = 0 := rfl
theorem Xtab21_8 (h s : ℝ) : Xtab097N 21 8 h s = 0 := rfl
theorem Xtab21_9 (h s : ℝ) : Xtab097N 21 9 h s = 0 := rfl
theorem Xtab21_10 (h s : ℝ) : Xtab097N 21 10 h s = 0 := rfl
theorem Xtab21_11 (h s : ℝ) : Xtab097N 21 11 h s = 0 := rfl
theorem Xtab21_12 (h s : ℝ) : Xtab097N 21 12 h s = 0 := rfl
theorem Xtab21_13 (h s : ℝ) : Xtab097N 21 13 h s = 0 := rfl
theorem Xtab21_14 (h s : ℝ) : Xtab097N 21 14 h s = 0 := rfl
theorem Xtab21_15 (h s : ℝ) : Xtab097N 21 15 h s = 0 := rfl
theorem Xtab21_16 (h s : ℝ) : Xtab097N 21 16 h s = 0 := rfl
theorem Xtab21_17 (h s : ℝ) : Xtab097N 21 17 h s = 0 := rfl
theorem Xtab21_18 (h s : ℝ) : Xtab097N 21 18 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab21_19 (h s : ℝ) : Xtab097N 21 19 h s = 0 := rfl
theorem Xtab21_20 (h s : ℝ) : Xtab097N 21 20 h s = 0 := rfl
theorem Xtab21_21 (h s : ℝ) : Xtab097N 21 21 h s = 0 := rfl
theorem Xtab21_22 (h s : ℝ) : Xtab097N 21 22 h s = 0 := rfl
theorem Xtab21_23 (h s : ℝ) : Xtab097N 21 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row21 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 21 j = Xtab097 t 21 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX21, Xtab21_0, Xtab21_1, Xtab21_2, Xtab21_3, Xtab21_4, Xtab21_5, Xtab21_6, Xtab21_7, Xtab21_8, Xtab21_9, Xtab21_10, Xtab21_11, Xtab21_12, Xtab21_13, Xtab21_14, Xtab21_15, Xtab21_16, Xtab21_17, Xtab21_18, Xtab21_19, Xtab21_20, Xtab21_21, Xtab21_22, Xtab21_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX22 : ((22 : Fin 24) : ℕ) = 22 := rfl
theorem Xtab22_0 (h s : ℝ) : Xtab097N 22 0 h s = 0 := rfl
theorem Xtab22_1 (h s : ℝ) : Xtab097N 22 1 h s = -h := rfl
theorem Xtab22_2 (h s : ℝ) : Xtab097N 22 2 h s = 0 := rfl
theorem Xtab22_3 (h s : ℝ) : Xtab097N 22 3 h s = 0 := rfl
theorem Xtab22_4 (h s : ℝ) : Xtab097N 22 4 h s = 0 := rfl
theorem Xtab22_5 (h s : ℝ) : Xtab097N 22 5 h s = 0 := rfl
theorem Xtab22_6 (h s : ℝ) : Xtab097N 22 6 h s = 0 := rfl
theorem Xtab22_7 (h s : ℝ) : Xtab097N 22 7 h s = 0 := rfl
theorem Xtab22_8 (h s : ℝ) : Xtab097N 22 8 h s = 0 := rfl
theorem Xtab22_9 (h s : ℝ) : Xtab097N 22 9 h s = 0 := rfl
theorem Xtab22_10 (h s : ℝ) : Xtab097N 22 10 h s = 0 := rfl
theorem Xtab22_11 (h s : ℝ) : Xtab097N 22 11 h s = 0 := rfl
theorem Xtab22_12 (h s : ℝ) : Xtab097N 22 12 h s = 0 := rfl
theorem Xtab22_13 (h s : ℝ) : Xtab097N 22 13 h s = 0 := rfl
theorem Xtab22_14 (h s : ℝ) : Xtab097N 22 14 h s = 0 := rfl
theorem Xtab22_15 (h s : ℝ) : Xtab097N 22 15 h s = 0 := rfl
theorem Xtab22_16 (h s : ℝ) : Xtab097N 22 16 h s = 0 := rfl
theorem Xtab22_17 (h s : ℝ) : Xtab097N 22 17 h s = 0 := rfl
theorem Xtab22_18 (h s : ℝ) : Xtab097N 22 18 h s = 0 := rfl
theorem Xtab22_19 (h s : ℝ) : Xtab097N 22 19 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab22_20 (h s : ℝ) : Xtab097N 22 20 h s = 0 := rfl
theorem Xtab22_21 (h s : ℝ) : Xtab097N 22 21 h s = 0 := rfl
theorem Xtab22_22 (h s : ℝ) : Xtab097N 22 22 h s = 0 := rfl
theorem Xtab22_23 (h s : ℝ) : Xtab097N 22 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row22 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 22 j = Xtab097 t 22 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX22, Xtab22_0, Xtab22_1, Xtab22_2, Xtab22_3, Xtab22_4, Xtab22_5, Xtab22_6, Xtab22_7, Xtab22_8, Xtab22_9, Xtab22_10, Xtab22_11, Xtab22_12, Xtab22_13, Xtab22_14, Xtab22_15, Xtab22_16, Xtab22_17, Xtab22_18, Xtab22_19, Xtab22_20, Xtab22_21, Xtab22_22, Xtab22_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX23 : ((23 : Fin 24) : ℕ) = 23 := rfl
theorem Xtab23_0 (h s : ℝ) : Xtab097N 23 0 h s = 0 := rfl
theorem Xtab23_1 (h s : ℝ) : Xtab097N 23 1 h s = 0 := rfl
theorem Xtab23_2 (h s : ℝ) : Xtab097N 23 2 h s = -h := rfl
theorem Xtab23_3 (h s : ℝ) : Xtab097N 23 3 h s = 0 := rfl
theorem Xtab23_4 (h s : ℝ) : Xtab097N 23 4 h s = 0 := rfl
theorem Xtab23_5 (h s : ℝ) : Xtab097N 23 5 h s = 0 := rfl
theorem Xtab23_6 (h s : ℝ) : Xtab097N 23 6 h s = 0 := rfl
theorem Xtab23_7 (h s : ℝ) : Xtab097N 23 7 h s = 0 := rfl
theorem Xtab23_8 (h s : ℝ) : Xtab097N 23 8 h s = 0 := rfl
theorem Xtab23_9 (h s : ℝ) : Xtab097N 23 9 h s = 0 := rfl
theorem Xtab23_10 (h s : ℝ) : Xtab097N 23 10 h s = 0 := rfl
theorem Xtab23_11 (h s : ℝ) : Xtab097N 23 11 h s = 0 := rfl
theorem Xtab23_12 (h s : ℝ) : Xtab097N 23 12 h s = 0 := rfl
theorem Xtab23_13 (h s : ℝ) : Xtab097N 23 13 h s = 0 := rfl
theorem Xtab23_14 (h s : ℝ) : Xtab097N 23 14 h s = 0 := rfl
theorem Xtab23_15 (h s : ℝ) : Xtab097N 23 15 h s = 0 := rfl
theorem Xtab23_16 (h s : ℝ) : Xtab097N 23 16 h s = 0 := rfl
theorem Xtab23_17 (h s : ℝ) : Xtab097N 23 17 h s = 0 := rfl
theorem Xtab23_18 (h s : ℝ) : Xtab097N 23 18 h s = 0 := rfl
theorem Xtab23_19 (h s : ℝ) : Xtab097N 23 19 h s = 0 := rfl
theorem Xtab23_20 (h s : ℝ) : Xtab097N 23 20 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab23_21 (h s : ℝ) : Xtab097N 23 21 h s = 0 := rfl
theorem Xtab23_22 (h s : ℝ) : Xtab097N 23 22 h s = 0 := rfl
theorem Xtab23_23 (h s : ℝ) : Xtab097N 23 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row23 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 23 j = Xtab097 t 23 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX23, Xtab23_0, Xtab23_1, Xtab23_2, Xtab23_3, Xtab23_4, Xtab23_5, Xtab23_6, Xtab23_7, Xtab23_8, Xtab23_9, Xtab23_10, Xtab23_11, Xtab23_12, Xtab23_13, Xtab23_14, Xtab23_15, Xtab23_16, Xtab23_17, Xtab23_18, Xtab23_19, Xtab23_20, Xtab23_21, Xtab23_22, Xtab23_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWXRows5097
