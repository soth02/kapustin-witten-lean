import SourceCheck096
/- Packet 097, lane B -- ACTUAL X correspondence, rows [12, 13, 14, 15], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWXRows3097

open KWPhysK2096 KWSparse097

theorem fvX12 : ((12 : Fin 24) : ℕ) = 12 := rfl
theorem Xtab12_0 (h s : ℝ) : Xtab097N 12 0 h s = 0 := rfl
theorem Xtab12_1 (h s : ℝ) : Xtab097N 12 1 h s = 0 := rfl
theorem Xtab12_2 (h s : ℝ) : Xtab097N 12 2 h s = 0 := rfl
theorem Xtab12_3 (h s : ℝ) : Xtab097N 12 3 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab12_4 (h s : ℝ) : Xtab097N 12 4 h s = 0 := rfl
theorem Xtab12_5 (h s : ℝ) : Xtab097N 12 5 h s = 0 := rfl
theorem Xtab12_6 (h s : ℝ) : Xtab097N 12 6 h s = 0 := rfl
theorem Xtab12_7 (h s : ℝ) : Xtab097N 12 7 h s = 0 := rfl
theorem Xtab12_8 (h s : ℝ) : Xtab097N 12 8 h s = 0 := rfl
theorem Xtab12_9 (h s : ℝ) : Xtab097N 12 9 h s = h := rfl
theorem Xtab12_10 (h s : ℝ) : Xtab097N 12 10 h s = 0 := rfl
theorem Xtab12_11 (h s : ℝ) : Xtab097N 12 11 h s = 0 := rfl
theorem Xtab12_12 (h s : ℝ) : Xtab097N 12 12 h s = 0 := rfl
theorem Xtab12_13 (h s : ℝ) : Xtab097N 12 13 h s = 0 := rfl
theorem Xtab12_14 (h s : ℝ) : Xtab097N 12 14 h s = 0 := rfl
theorem Xtab12_15 (h s : ℝ) : Xtab097N 12 15 h s = 0 := rfl
theorem Xtab12_16 (h s : ℝ) : Xtab097N 12 16 h s = 0 := rfl
theorem Xtab12_17 (h s : ℝ) : Xtab097N 12 17 h s = 0 := rfl
theorem Xtab12_18 (h s : ℝ) : Xtab097N 12 18 h s = 0 := rfl
theorem Xtab12_19 (h s : ℝ) : Xtab097N 12 19 h s = 0 := rfl
theorem Xtab12_20 (h s : ℝ) : Xtab097N 12 20 h s = 0 := rfl
theorem Xtab12_21 (h s : ℝ) : Xtab097N 12 21 h s = 0 := rfl
theorem Xtab12_22 (h s : ℝ) : Xtab097N 12 22 h s = 0 := rfl
theorem Xtab12_23 (h s : ℝ) : Xtab097N 12 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row12 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 12 j = Xtab097 t 12 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX12, Xtab12_0, Xtab12_1, Xtab12_2, Xtab12_3, Xtab12_4, Xtab12_5, Xtab12_6, Xtab12_7, Xtab12_8, Xtab12_9, Xtab12_10, Xtab12_11, Xtab12_12, Xtab12_13, Xtab12_14, Xtab12_15, Xtab12_16, Xtab12_17, Xtab12_18, Xtab12_19, Xtab12_20, Xtab12_21, Xtab12_22, Xtab12_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX13 : ((13 : Fin 24) : ℕ) = 13 := rfl
theorem Xtab13_0 (h s : ℝ) : Xtab097N 13 0 h s = 0 := rfl
theorem Xtab13_1 (h s : ℝ) : Xtab097N 13 1 h s = 0 := rfl
theorem Xtab13_2 (h s : ℝ) : Xtab097N 13 2 h s = 0 := rfl
theorem Xtab13_3 (h s : ℝ) : Xtab097N 13 3 h s = 0 := rfl
theorem Xtab13_4 (h s : ℝ) : Xtab097N 13 4 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab13_5 (h s : ℝ) : Xtab097N 13 5 h s = 0 := rfl
theorem Xtab13_6 (h s : ℝ) : Xtab097N 13 6 h s = 0 := rfl
theorem Xtab13_7 (h s : ℝ) : Xtab097N 13 7 h s = 0 := rfl
theorem Xtab13_8 (h s : ℝ) : Xtab097N 13 8 h s = 0 := rfl
theorem Xtab13_9 (h s : ℝ) : Xtab097N 13 9 h s = 0 := rfl
theorem Xtab13_10 (h s : ℝ) : Xtab097N 13 10 h s = h := rfl
theorem Xtab13_11 (h s : ℝ) : Xtab097N 13 11 h s = 0 := rfl
theorem Xtab13_12 (h s : ℝ) : Xtab097N 13 12 h s = 0 := rfl
theorem Xtab13_13 (h s : ℝ) : Xtab097N 13 13 h s = 0 := rfl
theorem Xtab13_14 (h s : ℝ) : Xtab097N 13 14 h s = 0 := rfl
theorem Xtab13_15 (h s : ℝ) : Xtab097N 13 15 h s = 0 := rfl
theorem Xtab13_16 (h s : ℝ) : Xtab097N 13 16 h s = 0 := rfl
theorem Xtab13_17 (h s : ℝ) : Xtab097N 13 17 h s = 0 := rfl
theorem Xtab13_18 (h s : ℝ) : Xtab097N 13 18 h s = 0 := rfl
theorem Xtab13_19 (h s : ℝ) : Xtab097N 13 19 h s = 0 := rfl
theorem Xtab13_20 (h s : ℝ) : Xtab097N 13 20 h s = 0 := rfl
theorem Xtab13_21 (h s : ℝ) : Xtab097N 13 21 h s = 0 := rfl
theorem Xtab13_22 (h s : ℝ) : Xtab097N 13 22 h s = 0 := rfl
theorem Xtab13_23 (h s : ℝ) : Xtab097N 13 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row13 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 13 j = Xtab097 t 13 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX13, Xtab13_0, Xtab13_1, Xtab13_2, Xtab13_3, Xtab13_4, Xtab13_5, Xtab13_6, Xtab13_7, Xtab13_8, Xtab13_9, Xtab13_10, Xtab13_11, Xtab13_12, Xtab13_13, Xtab13_14, Xtab13_15, Xtab13_16, Xtab13_17, Xtab13_18, Xtab13_19, Xtab13_20, Xtab13_21, Xtab13_22, Xtab13_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX14 : ((14 : Fin 24) : ℕ) = 14 := rfl
theorem Xtab14_0 (h s : ℝ) : Xtab097N 14 0 h s = 0 := rfl
theorem Xtab14_1 (h s : ℝ) : Xtab097N 14 1 h s = 0 := rfl
theorem Xtab14_2 (h s : ℝ) : Xtab097N 14 2 h s = 0 := rfl
theorem Xtab14_3 (h s : ℝ) : Xtab097N 14 3 h s = 0 := rfl
theorem Xtab14_4 (h s : ℝ) : Xtab097N 14 4 h s = 0 := rfl
theorem Xtab14_5 (h s : ℝ) : Xtab097N 14 5 h s = -h ^ 2 / s + (1 : ℝ) / s := rfl
theorem Xtab14_6 (h s : ℝ) : Xtab097N 14 6 h s = 0 := rfl
theorem Xtab14_7 (h s : ℝ) : Xtab097N 14 7 h s = 0 := rfl
theorem Xtab14_8 (h s : ℝ) : Xtab097N 14 8 h s = 0 := rfl
theorem Xtab14_9 (h s : ℝ) : Xtab097N 14 9 h s = 0 := rfl
theorem Xtab14_10 (h s : ℝ) : Xtab097N 14 10 h s = 0 := rfl
theorem Xtab14_11 (h s : ℝ) : Xtab097N 14 11 h s = h := rfl
theorem Xtab14_12 (h s : ℝ) : Xtab097N 14 12 h s = 0 := rfl
theorem Xtab14_13 (h s : ℝ) : Xtab097N 14 13 h s = 0 := rfl
theorem Xtab14_14 (h s : ℝ) : Xtab097N 14 14 h s = 0 := rfl
theorem Xtab14_15 (h s : ℝ) : Xtab097N 14 15 h s = 0 := rfl
theorem Xtab14_16 (h s : ℝ) : Xtab097N 14 16 h s = 0 := rfl
theorem Xtab14_17 (h s : ℝ) : Xtab097N 14 17 h s = 0 := rfl
theorem Xtab14_18 (h s : ℝ) : Xtab097N 14 18 h s = 0 := rfl
theorem Xtab14_19 (h s : ℝ) : Xtab097N 14 19 h s = 0 := rfl
theorem Xtab14_20 (h s : ℝ) : Xtab097N 14 20 h s = 0 := rfl
theorem Xtab14_21 (h s : ℝ) : Xtab097N 14 21 h s = 0 := rfl
theorem Xtab14_22 (h s : ℝ) : Xtab097N 14 22 h s = 0 := rfl
theorem Xtab14_23 (h s : ℝ) : Xtab097N 14 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row14 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 14 j = Xtab097 t 14 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX14, Xtab14_0, Xtab14_1, Xtab14_2, Xtab14_3, Xtab14_4, Xtab14_5, Xtab14_6, Xtab14_7, Xtab14_8, Xtab14_9, Xtab14_10, Xtab14_11, Xtab14_12, Xtab14_13, Xtab14_14, Xtab14_15, Xtab14_16, Xtab14_17, Xtab14_18, Xtab14_19, Xtab14_20, Xtab14_21, Xtab14_22, Xtab14_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvX15 : ((15 : Fin 24) : ℕ) = 15 := rfl
theorem Xtab15_0 (h s : ℝ) : Xtab097N 15 0 h s = h ^ 2 / s - (1 : ℝ) / s := rfl
theorem Xtab15_1 (h s : ℝ) : Xtab097N 15 1 h s = 0 := rfl
theorem Xtab15_2 (h s : ℝ) : Xtab097N 15 2 h s = 0 := rfl
theorem Xtab15_3 (h s : ℝ) : Xtab097N 15 3 h s = 0 := rfl
theorem Xtab15_4 (h s : ℝ) : Xtab097N 15 4 h s = 0 := rfl
theorem Xtab15_5 (h s : ℝ) : Xtab097N 15 5 h s = 0 := rfl
theorem Xtab15_6 (h s : ℝ) : Xtab097N 15 6 h s = 0 := rfl
theorem Xtab15_7 (h s : ℝ) : Xtab097N 15 7 h s = 0 := rfl
theorem Xtab15_8 (h s : ℝ) : Xtab097N 15 8 h s = 0 := rfl
theorem Xtab15_9 (h s : ℝ) : Xtab097N 15 9 h s = 0 := rfl
theorem Xtab15_10 (h s : ℝ) : Xtab097N 15 10 h s = 0 := rfl
theorem Xtab15_11 (h s : ℝ) : Xtab097N 15 11 h s = 0 := rfl
theorem Xtab15_12 (h s : ℝ) : Xtab097N 15 12 h s = 0 := rfl
theorem Xtab15_13 (h s : ℝ) : Xtab097N 15 13 h s = 0 := rfl
theorem Xtab15_14 (h s : ℝ) : Xtab097N 15 14 h s = 0 := rfl
theorem Xtab15_15 (h s : ℝ) : Xtab097N 15 15 h s = 0 := rfl
theorem Xtab15_16 (h s : ℝ) : Xtab097N 15 16 h s = 0 := rfl
theorem Xtab15_17 (h s : ℝ) : Xtab097N 15 17 h s = 0 := rfl
theorem Xtab15_18 (h s : ℝ) : Xtab097N 15 18 h s = -h := rfl
theorem Xtab15_19 (h s : ℝ) : Xtab097N 15 19 h s = 0 := rfl
theorem Xtab15_20 (h s : ℝ) : Xtab097N 15 20 h s = 0 := rfl
theorem Xtab15_21 (h s : ℝ) : Xtab097N 15 21 h s = 0 := rfl
theorem Xtab15_22 (h s : ℝ) : Xtab097N 15 22 h s = 0 := rfl
theorem Xtab15_23 (h s : ℝ) : Xtab097N 15 23 h s = 0 := rfl

theorem X096_eq_Xtab097_row15 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    X096 t 15 j = Xtab097 t 15 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  rw [Xtab097_def]
  fin_cases j <;>
    simp only [X096, matA096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_A055_0, KWSrcCheck096.src_A055_1, KWSrcCheck096.src_A055_2, KWSrcCheck096.src_A055_3, KWSrcCheck096.src_A055_4, KWSrcCheck096.src_A055_5, KWSrcCheck096.src_A055_6, KWSrcCheck096.src_A055_7, KWSrcCheck096.src_A055_8, KWSrcCheck096.src_A055_9, KWSrcCheck096.src_A055_10, KWSrcCheck096.src_A055_11, KWSrcCheck096.src_A055_12, KWSrcCheck096.src_A055_13, KWSrcCheck096.src_A055_14, KWSrcCheck096.src_A055_15, KWSrcCheck096.src_A055_16, KWSrcCheck096.src_A055_17, KWSrcCheck096.src_A055_18, KWSrcCheck096.src_A055_19, KWSrcCheck096.src_A055_20, KWSrcCheck096.src_A055_21, KWSrcCheck096.src_A055_22, KWSrcCheck096.src_A055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvX15, Xtab15_0, Xtab15_1, Xtab15_2, Xtab15_3, Xtab15_4, Xtab15_5, Xtab15_6, Xtab15_7, Xtab15_8, Xtab15_9, Xtab15_10, Xtab15_11, Xtab15_12, Xtab15_13, Xtab15_14, Xtab15_15, Xtab15_16, Xtab15_17, Xtab15_18, Xtab15_19, Xtab15_20, Xtab15_21, Xtab15_22, Xtab15_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWXRows3097
