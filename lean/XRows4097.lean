import SourceCheck096
/- Packet 097, lane B -- ACTUAL X correspondence, rows [16, 17, 18, 19], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWXRows4097

open KWPhysK2096 KWSparse097

theorem fvX16 : ((16 : Fin 24) : ℕ) = 16 := rfl
theorem Xtab16_0 (h s : ℝ) : Xtab097N 16 0 h s = 0 := rfl
theorem Xtab16_1 (h s : ℝ) : Xtab097N 16 1 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab16_2 (h s : ℝ) : Xtab097N 16 2 h s = 0 := rfl
theorem Xtab16_3 (h s : ℝ) : Xtab097N 16 3 h s = 0 := rfl
theorem Xtab16_4 (h s : ℝ) : Xtab097N 16 4 h s = 0 := rfl
theorem Xtab16_5 (h s : ℝ) : Xtab097N 16 5 h s = 0 := rfl
theorem Xtab16_6 (h s : ℝ) : Xtab097N 16 6 h s = 0 := rfl
theorem Xtab16_7 (h s : ℝ) : Xtab097N 16 7 h s = 0 := rfl
theorem Xtab16_8 (h s : ℝ) : Xtab097N 16 8 h s = 0 := rfl
theorem Xtab16_9 (h s : ℝ) : Xtab097N 16 9 h s = 0 := rfl
theorem Xtab16_10 (h s : ℝ) : Xtab097N 16 10 h s = 0 := rfl
theorem Xtab16_11 (h s : ℝ) : Xtab097N 16 11 h s = 0 := rfl
theorem Xtab16_12 (h s : ℝ) : Xtab097N 16 12 h s = 0 := rfl
theorem Xtab16_13 (h s : ℝ) : Xtab097N 16 13 h s = 0 := rfl
theorem Xtab16_14 (h s : ℝ) : Xtab097N 16 14 h s = 0 := rfl
theorem Xtab16_15 (h s : ℝ) : Xtab097N 16 15 h s = 0 := rfl
theorem Xtab16_16 (h s : ℝ) : Xtab097N 16 16 h s = 0 := rfl
theorem Xtab16_17 (h s : ℝ) : Xtab097N 16 17 h s = 0 := rfl
theorem Xtab16_18 (h s : ℝ) : Xtab097N 16 18 h s = 0 := rfl
theorem Xtab16_19 (h s : ℝ) : Xtab097N 16 19 h s = -h := rfl
theorem Xtab16_20 (h s : ℝ) : Xtab097N 16 20 h s = 0 := rfl
theorem Xtab16_21 (h s : ℝ) : Xtab097N 16 21 h s = 0 := rfl
theorem Xtab16_22 (h s : ℝ) : Xtab097N 16 22 h s = 0 := rfl
theorem Xtab16_23 (h s : ℝ) : Xtab097N 16 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row16 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 16 j = Xtab097 t 16 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX16, Xtab16_0, Xtab16_1, Xtab16_2, Xtab16_3, Xtab16_4, Xtab16_5, Xtab16_6, Xtab16_7, Xtab16_8, Xtab16_9, Xtab16_10, Xtab16_11, Xtab16_12, Xtab16_13, Xtab16_14, Xtab16_15, Xtab16_16, Xtab16_17, Xtab16_18, Xtab16_19, Xtab16_20, Xtab16_21, Xtab16_22, Xtab16_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX17 : ((17 : Fin 24) : ℕ) = 17 := rfl
theorem Xtab17_0 (h s : ℝ) : Xtab097N 17 0 h s = 0 := rfl
theorem Xtab17_1 (h s : ℝ) : Xtab097N 17 1 h s = 0 := rfl
theorem Xtab17_2 (h s : ℝ) : Xtab097N 17 2 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab17_3 (h s : ℝ) : Xtab097N 17 3 h s = 0 := rfl
theorem Xtab17_4 (h s : ℝ) : Xtab097N 17 4 h s = 0 := rfl
theorem Xtab17_5 (h s : ℝ) : Xtab097N 17 5 h s = 0 := rfl
theorem Xtab17_6 (h s : ℝ) : Xtab097N 17 6 h s = 0 := rfl
theorem Xtab17_7 (h s : ℝ) : Xtab097N 17 7 h s = 0 := rfl
theorem Xtab17_8 (h s : ℝ) : Xtab097N 17 8 h s = 0 := rfl
theorem Xtab17_9 (h s : ℝ) : Xtab097N 17 9 h s = 0 := rfl
theorem Xtab17_10 (h s : ℝ) : Xtab097N 17 10 h s = 0 := rfl
theorem Xtab17_11 (h s : ℝ) : Xtab097N 17 11 h s = 0 := rfl
theorem Xtab17_12 (h s : ℝ) : Xtab097N 17 12 h s = 0 := rfl
theorem Xtab17_13 (h s : ℝ) : Xtab097N 17 13 h s = 0 := rfl
theorem Xtab17_14 (h s : ℝ) : Xtab097N 17 14 h s = 0 := rfl
theorem Xtab17_15 (h s : ℝ) : Xtab097N 17 15 h s = 0 := rfl
theorem Xtab17_16 (h s : ℝ) : Xtab097N 17 16 h s = 0 := rfl
theorem Xtab17_17 (h s : ℝ) : Xtab097N 17 17 h s = 0 := rfl
theorem Xtab17_18 (h s : ℝ) : Xtab097N 17 18 h s = 0 := rfl
theorem Xtab17_19 (h s : ℝ) : Xtab097N 17 19 h s = 0 := rfl
theorem Xtab17_20 (h s : ℝ) : Xtab097N 17 20 h s = -h := rfl
theorem Xtab17_21 (h s : ℝ) : Xtab097N 17 21 h s = 0 := rfl
theorem Xtab17_22 (h s : ℝ) : Xtab097N 17 22 h s = 0 := rfl
theorem Xtab17_23 (h s : ℝ) : Xtab097N 17 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row17 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 17 j = Xtab097 t 17 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX17, Xtab17_0, Xtab17_1, Xtab17_2, Xtab17_3, Xtab17_4, Xtab17_5, Xtab17_6, Xtab17_7, Xtab17_8, Xtab17_9, Xtab17_10, Xtab17_11, Xtab17_12, Xtab17_13, Xtab17_14, Xtab17_15, Xtab17_16, Xtab17_17, Xtab17_18, Xtab17_19, Xtab17_20, Xtab17_21, Xtab17_22, Xtab17_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX18 : ((18 : Fin 24) : ℕ) = 18 := rfl
theorem Xtab18_0 (h s : ℝ) : Xtab097N 18 0 h s = 0 := rfl
theorem Xtab18_1 (h s : ℝ) : Xtab097N 18 1 h s = 0 := rfl
theorem Xtab18_2 (h s : ℝ) : Xtab097N 18 2 h s = 0 := rfl
theorem Xtab18_3 (h s : ℝ) : Xtab097N 18 3 h s = 0 := rfl
theorem Xtab18_4 (h s : ℝ) : Xtab097N 18 4 h s = 0 := rfl
theorem Xtab18_5 (h s : ℝ) : Xtab097N 18 5 h s = 0 := rfl
theorem Xtab18_6 (h s : ℝ) : Xtab097N 18 6 h s = 0 := rfl
theorem Xtab18_7 (h s : ℝ) : Xtab097N 18 7 h s = 0 := rfl
theorem Xtab18_8 (h s : ℝ) : Xtab097N 18 8 h s = 0 := rfl
theorem Xtab18_9 (h s : ℝ) : Xtab097N 18 9 h s = 0 := rfl
theorem Xtab18_10 (h s : ℝ) : Xtab097N 18 10 h s = 0 := rfl
theorem Xtab18_11 (h s : ℝ) : Xtab097N 18 11 h s = 0 := rfl
theorem Xtab18_12 (h s : ℝ) : Xtab097N 18 12 h s = 0 := rfl
theorem Xtab18_13 (h s : ℝ) : Xtab097N 18 13 h s = 0 := rfl
theorem Xtab18_14 (h s : ℝ) : Xtab097N 18 14 h s = 0 := rfl
theorem Xtab18_15 (h s : ℝ) : Xtab097N 18 15 h s = h := rfl
theorem Xtab18_16 (h s : ℝ) : Xtab097N 18 16 h s = 0 := rfl
theorem Xtab18_17 (h s : ℝ) : Xtab097N 18 17 h s = 0 := rfl
theorem Xtab18_18 (h s : ℝ) : Xtab097N 18 18 h s = 0 := rfl
theorem Xtab18_19 (h s : ℝ) : Xtab097N 18 19 h s = 0 := rfl
theorem Xtab18_20 (h s : ℝ) : Xtab097N 18 20 h s = 0 := rfl
theorem Xtab18_21 (h s : ℝ) : Xtab097N 18 21 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab18_22 (h s : ℝ) : Xtab097N 18 22 h s = 0 := rfl
theorem Xtab18_23 (h s : ℝ) : Xtab097N 18 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row18 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 18 j = Xtab097 t 18 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX18, Xtab18_0, Xtab18_1, Xtab18_2, Xtab18_3, Xtab18_4, Xtab18_5, Xtab18_6, Xtab18_7, Xtab18_8, Xtab18_9, Xtab18_10, Xtab18_11, Xtab18_12, Xtab18_13, Xtab18_14, Xtab18_15, Xtab18_16, Xtab18_17, Xtab18_18, Xtab18_19, Xtab18_20, Xtab18_21, Xtab18_22, Xtab18_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX19 : ((19 : Fin 24) : ℕ) = 19 := rfl
theorem Xtab19_0 (h s : ℝ) : Xtab097N 19 0 h s = 0 := rfl
theorem Xtab19_1 (h s : ℝ) : Xtab097N 19 1 h s = 0 := rfl
theorem Xtab19_2 (h s : ℝ) : Xtab097N 19 2 h s = 0 := rfl
theorem Xtab19_3 (h s : ℝ) : Xtab097N 19 3 h s = 0 := rfl
theorem Xtab19_4 (h s : ℝ) : Xtab097N 19 4 h s = 0 := rfl
theorem Xtab19_5 (h s : ℝ) : Xtab097N 19 5 h s = 0 := rfl
theorem Xtab19_6 (h s : ℝ) : Xtab097N 19 6 h s = 0 := rfl
theorem Xtab19_7 (h s : ℝ) : Xtab097N 19 7 h s = 0 := rfl
theorem Xtab19_8 (h s : ℝ) : Xtab097N 19 8 h s = 0 := rfl
theorem Xtab19_9 (h s : ℝ) : Xtab097N 19 9 h s = 0 := rfl
theorem Xtab19_10 (h s : ℝ) : Xtab097N 19 10 h s = 0 := rfl
theorem Xtab19_11 (h s : ℝ) : Xtab097N 19 11 h s = 0 := rfl
theorem Xtab19_12 (h s : ℝ) : Xtab097N 19 12 h s = 0 := rfl
theorem Xtab19_13 (h s : ℝ) : Xtab097N 19 13 h s = 0 := rfl
theorem Xtab19_14 (h s : ℝ) : Xtab097N 19 14 h s = 0 := rfl
theorem Xtab19_15 (h s : ℝ) : Xtab097N 19 15 h s = 0 := rfl
theorem Xtab19_16 (h s : ℝ) : Xtab097N 19 16 h s = h := rfl
theorem Xtab19_17 (h s : ℝ) : Xtab097N 19 17 h s = 0 := rfl
theorem Xtab19_18 (h s : ℝ) : Xtab097N 19 18 h s = 0 := rfl
theorem Xtab19_19 (h s : ℝ) : Xtab097N 19 19 h s = 0 := rfl
theorem Xtab19_20 (h s : ℝ) : Xtab097N 19 20 h s = 0 := rfl
theorem Xtab19_21 (h s : ℝ) : Xtab097N 19 21 h s = 0 := rfl
theorem Xtab19_22 (h s : ℝ) : Xtab097N 19 22 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab19_23 (h s : ℝ) : Xtab097N 19 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row19 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 19 j = Xtab097 t 19 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX19, Xtab19_0, Xtab19_1, Xtab19_2, Xtab19_3, Xtab19_4, Xtab19_5, Xtab19_6, Xtab19_7, Xtab19_8, Xtab19_9, Xtab19_10, Xtab19_11, Xtab19_12, Xtab19_13, Xtab19_14, Xtab19_15, Xtab19_16, Xtab19_17, Xtab19_18, Xtab19_19, Xtab19_20, Xtab19_21, Xtab19_22, Xtab19_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWXRows4097
