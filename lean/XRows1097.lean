import SourceCheck096
/- Packet 097, lane B -- ACTUAL X correspondence, rows [4, 5, 6, 7], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWXRows1097

open KWPhysK2096 KWSparse097

theorem fvX4 : ((4 : Fin 24) : ℕ) = 4 := rfl
theorem Xtab4_0 (h s : ℝ) : Xtab097N 4 0 h s = 0 := rfl
theorem Xtab4_1 (h s : ℝ) : Xtab097N 4 1 h s = 0 := rfl
theorem Xtab4_2 (h s : ℝ) : Xtab097N 4 2 h s = 0 := rfl
theorem Xtab4_3 (h s : ℝ) : Xtab097N 4 3 h s = 0 := rfl
theorem Xtab4_4 (h s : ℝ) : Xtab097N 4 4 h s = 0 := rfl
theorem Xtab4_5 (h s : ℝ) : Xtab097N 4 5 h s = 0 := rfl
theorem Xtab4_6 (h s : ℝ) : Xtab097N 4 6 h s = 0 := rfl
theorem Xtab4_7 (h s : ℝ) : Xtab097N 4 7 h s = -h := rfl
theorem Xtab4_8 (h s : ℝ) : Xtab097N 4 8 h s = 0 := rfl
theorem Xtab4_9 (h s : ℝ) : Xtab097N 4 9 h s = 0 := rfl
theorem Xtab4_10 (h s : ℝ) : Xtab097N 4 10 h s = 0 := rfl
theorem Xtab4_11 (h s : ℝ) : Xtab097N 4 11 h s = 0 := rfl
theorem Xtab4_12 (h s : ℝ) : Xtab097N 4 12 h s = 0 := rfl
theorem Xtab4_13 (h s : ℝ) : Xtab097N 4 13 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab4_14 (h s : ℝ) : Xtab097N 4 14 h s = 0 := rfl
theorem Xtab4_15 (h s : ℝ) : Xtab097N 4 15 h s = 0 := rfl
theorem Xtab4_16 (h s : ℝ) : Xtab097N 4 16 h s = 0 := rfl
theorem Xtab4_17 (h s : ℝ) : Xtab097N 4 17 h s = 0 := rfl
theorem Xtab4_18 (h s : ℝ) : Xtab097N 4 18 h s = 0 := rfl
theorem Xtab4_19 (h s : ℝ) : Xtab097N 4 19 h s = 0 := rfl
theorem Xtab4_20 (h s : ℝ) : Xtab097N 4 20 h s = 0 := rfl
theorem Xtab4_21 (h s : ℝ) : Xtab097N 4 21 h s = 0 := rfl
theorem Xtab4_22 (h s : ℝ) : Xtab097N 4 22 h s = 0 := rfl
theorem Xtab4_23 (h s : ℝ) : Xtab097N 4 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row4 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 4 j = Xtab097 t 4 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX4, Xtab4_0, Xtab4_1, Xtab4_2, Xtab4_3, Xtab4_4, Xtab4_5, Xtab4_6, Xtab4_7, Xtab4_8, Xtab4_9, Xtab4_10, Xtab4_11, Xtab4_12, Xtab4_13, Xtab4_14, Xtab4_15, Xtab4_16, Xtab4_17, Xtab4_18, Xtab4_19, Xtab4_20, Xtab4_21, Xtab4_22, Xtab4_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX5 : ((5 : Fin 24) : ℕ) = 5 := rfl
theorem Xtab5_0 (h s : ℝ) : Xtab097N 5 0 h s = 0 := rfl
theorem Xtab5_1 (h s : ℝ) : Xtab097N 5 1 h s = 0 := rfl
theorem Xtab5_2 (h s : ℝ) : Xtab097N 5 2 h s = 0 := rfl
theorem Xtab5_3 (h s : ℝ) : Xtab097N 5 3 h s = 0 := rfl
theorem Xtab5_4 (h s : ℝ) : Xtab097N 5 4 h s = 0 := rfl
theorem Xtab5_5 (h s : ℝ) : Xtab097N 5 5 h s = 0 := rfl
theorem Xtab5_6 (h s : ℝ) : Xtab097N 5 6 h s = 0 := rfl
theorem Xtab5_7 (h s : ℝ) : Xtab097N 5 7 h s = 0 := rfl
theorem Xtab5_8 (h s : ℝ) : Xtab097N 5 8 h s = -h := rfl
theorem Xtab5_9 (h s : ℝ) : Xtab097N 5 9 h s = 0 := rfl
theorem Xtab5_10 (h s : ℝ) : Xtab097N 5 10 h s = 0 := rfl
theorem Xtab5_11 (h s : ℝ) : Xtab097N 5 11 h s = 0 := rfl
theorem Xtab5_12 (h s : ℝ) : Xtab097N 5 12 h s = 0 := rfl
theorem Xtab5_13 (h s : ℝ) : Xtab097N 5 13 h s = 0 := rfl
theorem Xtab5_14 (h s : ℝ) : Xtab097N 5 14 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab5_15 (h s : ℝ) : Xtab097N 5 15 h s = 0 := rfl
theorem Xtab5_16 (h s : ℝ) : Xtab097N 5 16 h s = 0 := rfl
theorem Xtab5_17 (h s : ℝ) : Xtab097N 5 17 h s = 0 := rfl
theorem Xtab5_18 (h s : ℝ) : Xtab097N 5 18 h s = 0 := rfl
theorem Xtab5_19 (h s : ℝ) : Xtab097N 5 19 h s = 0 := rfl
theorem Xtab5_20 (h s : ℝ) : Xtab097N 5 20 h s = 0 := rfl
theorem Xtab5_21 (h s : ℝ) : Xtab097N 5 21 h s = 0 := rfl
theorem Xtab5_22 (h s : ℝ) : Xtab097N 5 22 h s = 0 := rfl
theorem Xtab5_23 (h s : ℝ) : Xtab097N 5 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row5 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 5 j = Xtab097 t 5 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX5, Xtab5_0, Xtab5_1, Xtab5_2, Xtab5_3, Xtab5_4, Xtab5_5, Xtab5_6, Xtab5_7, Xtab5_8, Xtab5_9, Xtab5_10, Xtab5_11, Xtab5_12, Xtab5_13, Xtab5_14, Xtab5_15, Xtab5_16, Xtab5_17, Xtab5_18, Xtab5_19, Xtab5_20, Xtab5_21, Xtab5_22, Xtab5_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX6 : ((6 : Fin 24) : ℕ) = 6 := rfl
theorem Xtab6_0 (h s : ℝ) : Xtab097N 6 0 h s = 0 := rfl
theorem Xtab6_1 (h s : ℝ) : Xtab097N 6 1 h s = 0 := rfl
theorem Xtab6_2 (h s : ℝ) : Xtab097N 6 2 h s = 0 := rfl
theorem Xtab6_3 (h s : ℝ) : Xtab097N 6 3 h s = h := rfl
theorem Xtab6_4 (h s : ℝ) : Xtab097N 6 4 h s = 0 := rfl
theorem Xtab6_5 (h s : ℝ) : Xtab097N 6 5 h s = 0 := rfl
theorem Xtab6_6 (h s : ℝ) : Xtab097N 6 6 h s = 0 := rfl
theorem Xtab6_7 (h s : ℝ) : Xtab097N 6 7 h s = 0 := rfl
theorem Xtab6_8 (h s : ℝ) : Xtab097N 6 8 h s = 0 := rfl
theorem Xtab6_9 (h s : ℝ) : Xtab097N 6 9 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab6_10 (h s : ℝ) : Xtab097N 6 10 h s = 0 := rfl
theorem Xtab6_11 (h s : ℝ) : Xtab097N 6 11 h s = 0 := rfl
theorem Xtab6_12 (h s : ℝ) : Xtab097N 6 12 h s = 0 := rfl
theorem Xtab6_13 (h s : ℝ) : Xtab097N 6 13 h s = 0 := rfl
theorem Xtab6_14 (h s : ℝ) : Xtab097N 6 14 h s = 0 := rfl
theorem Xtab6_15 (h s : ℝ) : Xtab097N 6 15 h s = 0 := rfl
theorem Xtab6_16 (h s : ℝ) : Xtab097N 6 16 h s = 0 := rfl
theorem Xtab6_17 (h s : ℝ) : Xtab097N 6 17 h s = 0 := rfl
theorem Xtab6_18 (h s : ℝ) : Xtab097N 6 18 h s = 0 := rfl
theorem Xtab6_19 (h s : ℝ) : Xtab097N 6 19 h s = 0 := rfl
theorem Xtab6_20 (h s : ℝ) : Xtab097N 6 20 h s = 0 := rfl
theorem Xtab6_21 (h s : ℝ) : Xtab097N 6 21 h s = 0 := rfl
theorem Xtab6_22 (h s : ℝ) : Xtab097N 6 22 h s = 0 := rfl
theorem Xtab6_23 (h s : ℝ) : Xtab097N 6 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row6 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 6 j = Xtab097 t 6 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX6, Xtab6_0, Xtab6_1, Xtab6_2, Xtab6_3, Xtab6_4, Xtab6_5, Xtab6_6, Xtab6_7, Xtab6_8, Xtab6_9, Xtab6_10, Xtab6_11, Xtab6_12, Xtab6_13, Xtab6_14, Xtab6_15, Xtab6_16, Xtab6_17, Xtab6_18, Xtab6_19, Xtab6_20, Xtab6_21, Xtab6_22, Xtab6_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX7 : ((7 : Fin 24) : ℕ) = 7 := rfl
theorem Xtab7_0 (h s : ℝ) : Xtab097N 7 0 h s = 0 := rfl
theorem Xtab7_1 (h s : ℝ) : Xtab097N 7 1 h s = 0 := rfl
theorem Xtab7_2 (h s : ℝ) : Xtab097N 7 2 h s = 0 := rfl
theorem Xtab7_3 (h s : ℝ) : Xtab097N 7 3 h s = 0 := rfl
theorem Xtab7_4 (h s : ℝ) : Xtab097N 7 4 h s = h := rfl
theorem Xtab7_5 (h s : ℝ) : Xtab097N 7 5 h s = 0 := rfl
theorem Xtab7_6 (h s : ℝ) : Xtab097N 7 6 h s = 0 := rfl
theorem Xtab7_7 (h s : ℝ) : Xtab097N 7 7 h s = 0 := rfl
theorem Xtab7_8 (h s : ℝ) : Xtab097N 7 8 h s = 0 := rfl
theorem Xtab7_9 (h s : ℝ) : Xtab097N 7 9 h s = 0 := rfl
theorem Xtab7_10 (h s : ℝ) : Xtab097N 7 10 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab7_11 (h s : ℝ) : Xtab097N 7 11 h s = 0 := rfl
theorem Xtab7_12 (h s : ℝ) : Xtab097N 7 12 h s = 0 := rfl
theorem Xtab7_13 (h s : ℝ) : Xtab097N 7 13 h s = 0 := rfl
theorem Xtab7_14 (h s : ℝ) : Xtab097N 7 14 h s = 0 := rfl
theorem Xtab7_15 (h s : ℝ) : Xtab097N 7 15 h s = 0 := rfl
theorem Xtab7_16 (h s : ℝ) : Xtab097N 7 16 h s = 0 := rfl
theorem Xtab7_17 (h s : ℝ) : Xtab097N 7 17 h s = 0 := rfl
theorem Xtab7_18 (h s : ℝ) : Xtab097N 7 18 h s = 0 := rfl
theorem Xtab7_19 (h s : ℝ) : Xtab097N 7 19 h s = 0 := rfl
theorem Xtab7_20 (h s : ℝ) : Xtab097N 7 20 h s = 0 := rfl
theorem Xtab7_21 (h s : ℝ) : Xtab097N 7 21 h s = 0 := rfl
theorem Xtab7_22 (h s : ℝ) : Xtab097N 7 22 h s = 0 := rfl
theorem Xtab7_23 (h s : ℝ) : Xtab097N 7 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row7 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 7 j = Xtab097 t 7 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX7, Xtab7_0, Xtab7_1, Xtab7_2, Xtab7_3, Xtab7_4, Xtab7_5, Xtab7_6, Xtab7_7, Xtab7_8, Xtab7_9, Xtab7_10, Xtab7_11, Xtab7_12, Xtab7_13, Xtab7_14, Xtab7_15, Xtab7_16, Xtab7_17, Xtab7_18, Xtab7_19, Xtab7_20, Xtab7_21, Xtab7_22, Xtab7_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWXRows1097
