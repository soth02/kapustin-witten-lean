import SourceCheck096
/- Packet 097, lane B -- ACTUAL X correspondence, rows [8, 9, 10, 11], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWXRows2097

open KWPhysK2096 KWSparse097

theorem fvX8 : ((8 : Fin 24) : ℕ) = 8 := rfl
theorem Xtab8_0 (h s : ℝ) : Xtab097N 8 0 h s = 0 := rfl
theorem Xtab8_1 (h s : ℝ) : Xtab097N 8 1 h s = 0 := rfl
theorem Xtab8_2 (h s : ℝ) : Xtab097N 8 2 h s = 0 := rfl
theorem Xtab8_3 (h s : ℝ) : Xtab097N 8 3 h s = 0 := rfl
theorem Xtab8_4 (h s : ℝ) : Xtab097N 8 4 h s = 0 := rfl
theorem Xtab8_5 (h s : ℝ) : Xtab097N 8 5 h s = h := rfl
theorem Xtab8_6 (h s : ℝ) : Xtab097N 8 6 h s = 0 := rfl
theorem Xtab8_7 (h s : ℝ) : Xtab097N 8 7 h s = 0 := rfl
theorem Xtab8_8 (h s : ℝ) : Xtab097N 8 8 h s = 0 := rfl
theorem Xtab8_9 (h s : ℝ) : Xtab097N 8 9 h s = 0 := rfl
theorem Xtab8_10 (h s : ℝ) : Xtab097N 8 10 h s = 0 := rfl
theorem Xtab8_11 (h s : ℝ) : Xtab097N 8 11 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab8_12 (h s : ℝ) : Xtab097N 8 12 h s = 0 := rfl
theorem Xtab8_13 (h s : ℝ) : Xtab097N 8 13 h s = 0 := rfl
theorem Xtab8_14 (h s : ℝ) : Xtab097N 8 14 h s = 0 := rfl
theorem Xtab8_15 (h s : ℝ) : Xtab097N 8 15 h s = 0 := rfl
theorem Xtab8_16 (h s : ℝ) : Xtab097N 8 16 h s = 0 := rfl
theorem Xtab8_17 (h s : ℝ) : Xtab097N 8 17 h s = 0 := rfl
theorem Xtab8_18 (h s : ℝ) : Xtab097N 8 18 h s = 0 := rfl
theorem Xtab8_19 (h s : ℝ) : Xtab097N 8 19 h s = 0 := rfl
theorem Xtab8_20 (h s : ℝ) : Xtab097N 8 20 h s = 0 := rfl
theorem Xtab8_21 (h s : ℝ) : Xtab097N 8 21 h s = 0 := rfl
theorem Xtab8_22 (h s : ℝ) : Xtab097N 8 22 h s = 0 := rfl
theorem Xtab8_23 (h s : ℝ) : Xtab097N 8 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row8 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 8 j = Xtab097 t 8 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX8, Xtab8_0, Xtab8_1, Xtab8_2, Xtab8_3, Xtab8_4, Xtab8_5, Xtab8_6, Xtab8_7, Xtab8_8, Xtab8_9, Xtab8_10, Xtab8_11, Xtab8_12, Xtab8_13, Xtab8_14, Xtab8_15, Xtab8_16, Xtab8_17, Xtab8_18, Xtab8_19, Xtab8_20, Xtab8_21, Xtab8_22, Xtab8_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX9 : ((9 : Fin 24) : ℕ) = 9 := rfl
theorem Xtab9_0 (h s : ℝ) : Xtab097N 9 0 h s = 0 := rfl
theorem Xtab9_1 (h s : ℝ) : Xtab097N 9 1 h s = 0 := rfl
theorem Xtab9_2 (h s : ℝ) : Xtab097N 9 2 h s = 0 := rfl
theorem Xtab9_3 (h s : ℝ) : Xtab097N 9 3 h s = 0 := rfl
theorem Xtab9_4 (h s : ℝ) : Xtab097N 9 4 h s = 0 := rfl
theorem Xtab9_5 (h s : ℝ) : Xtab097N 9 5 h s = 0 := rfl
theorem Xtab9_6 (h s : ℝ) : Xtab097N 9 6 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab9_7 (h s : ℝ) : Xtab097N 9 7 h s = 0 := rfl
theorem Xtab9_8 (h s : ℝ) : Xtab097N 9 8 h s = 0 := rfl
theorem Xtab9_9 (h s : ℝ) : Xtab097N 9 9 h s = 0 := rfl
theorem Xtab9_10 (h s : ℝ) : Xtab097N 9 10 h s = 0 := rfl
theorem Xtab9_11 (h s : ℝ) : Xtab097N 9 11 h s = 0 := rfl
theorem Xtab9_12 (h s : ℝ) : Xtab097N 9 12 h s = -h := rfl
theorem Xtab9_13 (h s : ℝ) : Xtab097N 9 13 h s = 0 := rfl
theorem Xtab9_14 (h s : ℝ) : Xtab097N 9 14 h s = 0 := rfl
theorem Xtab9_15 (h s : ℝ) : Xtab097N 9 15 h s = 0 := rfl
theorem Xtab9_16 (h s : ℝ) : Xtab097N 9 16 h s = 0 := rfl
theorem Xtab9_17 (h s : ℝ) : Xtab097N 9 17 h s = 0 := rfl
theorem Xtab9_18 (h s : ℝ) : Xtab097N 9 18 h s = 0 := rfl
theorem Xtab9_19 (h s : ℝ) : Xtab097N 9 19 h s = 0 := rfl
theorem Xtab9_20 (h s : ℝ) : Xtab097N 9 20 h s = 0 := rfl
theorem Xtab9_21 (h s : ℝ) : Xtab097N 9 21 h s = 0 := rfl
theorem Xtab9_22 (h s : ℝ) : Xtab097N 9 22 h s = 0 := rfl
theorem Xtab9_23 (h s : ℝ) : Xtab097N 9 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row9 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 9 j = Xtab097 t 9 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX9, Xtab9_0, Xtab9_1, Xtab9_2, Xtab9_3, Xtab9_4, Xtab9_5, Xtab9_6, Xtab9_7, Xtab9_8, Xtab9_9, Xtab9_10, Xtab9_11, Xtab9_12, Xtab9_13, Xtab9_14, Xtab9_15, Xtab9_16, Xtab9_17, Xtab9_18, Xtab9_19, Xtab9_20, Xtab9_21, Xtab9_22, Xtab9_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX10 : ((10 : Fin 24) : ℕ) = 10 := rfl
theorem Xtab10_0 (h s : ℝ) : Xtab097N 10 0 h s = 0 := rfl
theorem Xtab10_1 (h s : ℝ) : Xtab097N 10 1 h s = 0 := rfl
theorem Xtab10_2 (h s : ℝ) : Xtab097N 10 2 h s = 0 := rfl
theorem Xtab10_3 (h s : ℝ) : Xtab097N 10 3 h s = 0 := rfl
theorem Xtab10_4 (h s : ℝ) : Xtab097N 10 4 h s = 0 := rfl
theorem Xtab10_5 (h s : ℝ) : Xtab097N 10 5 h s = 0 := rfl
theorem Xtab10_6 (h s : ℝ) : Xtab097N 10 6 h s = 0 := rfl
theorem Xtab10_7 (h s : ℝ) : Xtab097N 10 7 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab10_8 (h s : ℝ) : Xtab097N 10 8 h s = 0 := rfl
theorem Xtab10_9 (h s : ℝ) : Xtab097N 10 9 h s = 0 := rfl
theorem Xtab10_10 (h s : ℝ) : Xtab097N 10 10 h s = 0 := rfl
theorem Xtab10_11 (h s : ℝ) : Xtab097N 10 11 h s = 0 := rfl
theorem Xtab10_12 (h s : ℝ) : Xtab097N 10 12 h s = 0 := rfl
theorem Xtab10_13 (h s : ℝ) : Xtab097N 10 13 h s = -h := rfl
theorem Xtab10_14 (h s : ℝ) : Xtab097N 10 14 h s = 0 := rfl
theorem Xtab10_15 (h s : ℝ) : Xtab097N 10 15 h s = 0 := rfl
theorem Xtab10_16 (h s : ℝ) : Xtab097N 10 16 h s = 0 := rfl
theorem Xtab10_17 (h s : ℝ) : Xtab097N 10 17 h s = 0 := rfl
theorem Xtab10_18 (h s : ℝ) : Xtab097N 10 18 h s = 0 := rfl
theorem Xtab10_19 (h s : ℝ) : Xtab097N 10 19 h s = 0 := rfl
theorem Xtab10_20 (h s : ℝ) : Xtab097N 10 20 h s = 0 := rfl
theorem Xtab10_21 (h s : ℝ) : Xtab097N 10 21 h s = 0 := rfl
theorem Xtab10_22 (h s : ℝ) : Xtab097N 10 22 h s = 0 := rfl
theorem Xtab10_23 (h s : ℝ) : Xtab097N 10 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row10 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 10 j = Xtab097 t 10 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX10, Xtab10_0, Xtab10_1, Xtab10_2, Xtab10_3, Xtab10_4, Xtab10_5, Xtab10_6, Xtab10_7, Xtab10_8, Xtab10_9, Xtab10_10, Xtab10_11, Xtab10_12, Xtab10_13, Xtab10_14, Xtab10_15, Xtab10_16, Xtab10_17, Xtab10_18, Xtab10_19, Xtab10_20, Xtab10_21, Xtab10_22, Xtab10_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX11 : ((11 : Fin 24) : ℕ) = 11 := rfl
theorem Xtab11_0 (h s : ℝ) : Xtab097N 11 0 h s = 0 := rfl
theorem Xtab11_1 (h s : ℝ) : Xtab097N 11 1 h s = 0 := rfl
theorem Xtab11_2 (h s : ℝ) : Xtab097N 11 2 h s = 0 := rfl
theorem Xtab11_3 (h s : ℝ) : Xtab097N 11 3 h s = 0 := rfl
theorem Xtab11_4 (h s : ℝ) : Xtab097N 11 4 h s = 0 := rfl
theorem Xtab11_5 (h s : ℝ) : Xtab097N 11 5 h s = 0 := rfl
theorem Xtab11_6 (h s : ℝ) : Xtab097N 11 6 h s = 0 := rfl
theorem Xtab11_7 (h s : ℝ) : Xtab097N 11 7 h s = 0 := rfl
theorem Xtab11_8 (h s : ℝ) : Xtab097N 11 8 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab11_9 (h s : ℝ) : Xtab097N 11 9 h s = 0 := rfl
theorem Xtab11_10 (h s : ℝ) : Xtab097N 11 10 h s = 0 := rfl
theorem Xtab11_11 (h s : ℝ) : Xtab097N 11 11 h s = 0 := rfl
theorem Xtab11_12 (h s : ℝ) : Xtab097N 11 12 h s = 0 := rfl
theorem Xtab11_13 (h s : ℝ) : Xtab097N 11 13 h s = 0 := rfl
theorem Xtab11_14 (h s : ℝ) : Xtab097N 11 14 h s = -h := rfl
theorem Xtab11_15 (h s : ℝ) : Xtab097N 11 15 h s = 0 := rfl
theorem Xtab11_16 (h s : ℝ) : Xtab097N 11 16 h s = 0 := rfl
theorem Xtab11_17 (h s : ℝ) : Xtab097N 11 17 h s = 0 := rfl
theorem Xtab11_18 (h s : ℝ) : Xtab097N 11 18 h s = 0 := rfl
theorem Xtab11_19 (h s : ℝ) : Xtab097N 11 19 h s = 0 := rfl
theorem Xtab11_20 (h s : ℝ) : Xtab097N 11 20 h s = 0 := rfl
theorem Xtab11_21 (h s : ℝ) : Xtab097N 11 21 h s = 0 := rfl
theorem Xtab11_22 (h s : ℝ) : Xtab097N 11 22 h s = 0 := rfl
theorem Xtab11_23 (h s : ℝ) : Xtab097N 11 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row11 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 11 j = Xtab097 t 11 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX11, Xtab11_0, Xtab11_1, Xtab11_2, Xtab11_3, Xtab11_4, Xtab11_5, Xtab11_6, Xtab11_7, Xtab11_8, Xtab11_9, Xtab11_10, Xtab11_11, Xtab11_12, Xtab11_13, Xtab11_14, Xtab11_15, Xtab11_16, Xtab11_17, Xtab11_18, Xtab11_19, Xtab11_20, Xtab11_21, Xtab11_22, Xtab11_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWXRows2097
