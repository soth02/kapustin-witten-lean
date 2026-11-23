import SourceCheck096
/- Packet 098, lane C -- ACTUAL Y correspondence, rows (12, 13, 14, 15), universal in `j`.
   Table right-hand sides are PARSED from the frozen 097 `Ytab097N`; none is retyped. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace KWYRows3098

open KWPhysK2096 KWSparse097

theorem fvY12 : ((12 : Fin 24) : ℕ) = 12 := rfl
theorem Ytab12_0 (h s : ℝ) : Ytab097N 12 0 h s = 0 := rfl
theorem Ytab12_1 (h s : ℝ) : Ytab097N 12 1 h s = -(1 : ℝ) / h := rfl
theorem Ytab12_2 (h s : ℝ) : Ytab097N 12 2 h s = 0 := rfl
theorem Ytab12_3 (h s : ℝ) : Ytab097N 12 3 h s = 0 := rfl
theorem Ytab12_4 (h s : ℝ) : Ytab097N 12 4 h s = 0 := rfl
theorem Ytab12_5 (h s : ℝ) : Ytab097N 12 5 h s = 0 := rfl
theorem Ytab12_6 (h s : ℝ) : Ytab097N 12 6 h s = 0 := rfl
theorem Ytab12_7 (h s : ℝ) : Ytab097N 12 7 h s = 0 := rfl
theorem Ytab12_8 (h s : ℝ) : Ytab097N 12 8 h s = 0 := rfl
theorem Ytab12_9 (h s : ℝ) : Ytab097N 12 9 h s = -(1 : ℝ) / s ^ 2 := rfl
theorem Ytab12_10 (h s : ℝ) : Ytab097N 12 10 h s = 0 := rfl
theorem Ytab12_11 (h s : ℝ) : Ytab097N 12 11 h s = 0 := rfl
theorem Ytab12_12 (h s : ℝ) : Ytab097N 12 12 h s = 0 := rfl
theorem Ytab12_13 (h s : ℝ) : Ytab097N 12 13 h s = 0 := rfl
theorem Ytab12_14 (h s : ℝ) : Ytab097N 12 14 h s = 0 := rfl
theorem Ytab12_15 (h s : ℝ) : Ytab097N 12 15 h s = 0 := rfl
theorem Ytab12_16 (h s : ℝ) : Ytab097N 12 16 h s = 0 := rfl
theorem Ytab12_17 (h s : ℝ) : Ytab097N 12 17 h s = 0 := rfl
theorem Ytab12_18 (h s : ℝ) : Ytab097N 12 18 h s = 0 := rfl
theorem Ytab12_19 (h s : ℝ) : Ytab097N 12 19 h s = 0 := rfl
theorem Ytab12_20 (h s : ℝ) : Ytab097N 12 20 h s = 0 := rfl
theorem Ytab12_21 (h s : ℝ) : Ytab097N 12 21 h s = 0 := rfl
theorem Ytab12_22 (h s : ℝ) : Ytab097N 12 22 h s = 0 := rfl
theorem Ytab12_23 (h s : ℝ) : Ytab097N 12 23 h s = -(1 : ℝ) / h := rfl

theorem Y096_eq_Ytab097_row12 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 12 j = Ytab097 t 12 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY12, Ytab12_0, Ytab12_1, Ytab12_2, Ytab12_3, Ytab12_4, Ytab12_5, Ytab12_6, Ytab12_7, Ytab12_8, Ytab12_9, Ytab12_10, Ytab12_11, Ytab12_12, Ytab12_13, Ytab12_14, Ytab12_15, Ytab12_16, Ytab12_17, Ytab12_18, Ytab12_19, Ytab12_20, Ytab12_21, Ytab12_22, Ytab12_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY13 : ((13 : Fin 24) : ℕ) = 13 := rfl
theorem Ytab13_0 (h s : ℝ) : Ytab097N 13 0 h s = (1 : ℝ) / h := rfl
theorem Ytab13_1 (h s : ℝ) : Ytab097N 13 1 h s = 0 := rfl
theorem Ytab13_2 (h s : ℝ) : Ytab097N 13 2 h s = 0 := rfl
theorem Ytab13_3 (h s : ℝ) : Ytab097N 13 3 h s = 0 := rfl
theorem Ytab13_4 (h s : ℝ) : Ytab097N 13 4 h s = 0 := rfl
theorem Ytab13_5 (h s : ℝ) : Ytab097N 13 5 h s = 0 := rfl
theorem Ytab13_6 (h s : ℝ) : Ytab097N 13 6 h s = 0 := rfl
theorem Ytab13_7 (h s : ℝ) : Ytab097N 13 7 h s = 0 := rfl
theorem Ytab13_8 (h s : ℝ) : Ytab097N 13 8 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab13_9 (h s : ℝ) : Ytab097N 13 9 h s = 0 := rfl
theorem Ytab13_10 (h s : ℝ) : Ytab097N 13 10 h s = -(1 : ℝ) / s ^ 2 := rfl
theorem Ytab13_11 (h s : ℝ) : Ytab097N 13 11 h s = 0 := rfl
theorem Ytab13_12 (h s : ℝ) : Ytab097N 13 12 h s = 0 := rfl
theorem Ytab13_13 (h s : ℝ) : Ytab097N 13 13 h s = 0 := rfl
theorem Ytab13_14 (h s : ℝ) : Ytab097N 13 14 h s = -(1 : ℝ) := rfl
theorem Ytab13_15 (h s : ℝ) : Ytab097N 13 15 h s = 0 := rfl
theorem Ytab13_16 (h s : ℝ) : Ytab097N 13 16 h s = 0 := rfl
theorem Ytab13_17 (h s : ℝ) : Ytab097N 13 17 h s = 0 := rfl
theorem Ytab13_18 (h s : ℝ) : Ytab097N 13 18 h s = 0 := rfl
theorem Ytab13_19 (h s : ℝ) : Ytab097N 13 19 h s = 0 := rfl
theorem Ytab13_20 (h s : ℝ) : Ytab097N 13 20 h s = 0 := rfl
theorem Ytab13_21 (h s : ℝ) : Ytab097N 13 21 h s = 0 := rfl
theorem Ytab13_22 (h s : ℝ) : Ytab097N 13 22 h s = 0 := rfl
theorem Ytab13_23 (h s : ℝ) : Ytab097N 13 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row13 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 13 j = Ytab097 t 13 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY13, Ytab13_0, Ytab13_1, Ytab13_2, Ytab13_3, Ytab13_4, Ytab13_5, Ytab13_6, Ytab13_7, Ytab13_8, Ytab13_9, Ytab13_10, Ytab13_11, Ytab13_12, Ytab13_13, Ytab13_14, Ytab13_15, Ytab13_16, Ytab13_17, Ytab13_18, Ytab13_19, Ytab13_20, Ytab13_21, Ytab13_22, Ytab13_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY14 : ((14 : Fin 24) : ℕ) = 14 := rfl
theorem Ytab14_0 (h s : ℝ) : Ytab097N 14 0 h s = 0 := rfl
theorem Ytab14_1 (h s : ℝ) : Ytab097N 14 1 h s = 0 := rfl
theorem Ytab14_2 (h s : ℝ) : Ytab097N 14 2 h s = 0 := rfl
theorem Ytab14_3 (h s : ℝ) : Ytab097N 14 3 h s = 0 := rfl
theorem Ytab14_4 (h s : ℝ) : Ytab097N 14 4 h s = 0 := rfl
theorem Ytab14_5 (h s : ℝ) : Ytab097N 14 5 h s = 0 := rfl
theorem Ytab14_6 (h s : ℝ) : Ytab097N 14 6 h s = 0 := rfl
theorem Ytab14_7 (h s : ℝ) : Ytab097N 14 7 h s = -h / s - (1 : ℝ) / (h * s) := rfl
theorem Ytab14_8 (h s : ℝ) : Ytab097N 14 8 h s = 0 := rfl
theorem Ytab14_9 (h s : ℝ) : Ytab097N 14 9 h s = 0 := rfl
theorem Ytab14_10 (h s : ℝ) : Ytab097N 14 10 h s = 0 := rfl
theorem Ytab14_11 (h s : ℝ) : Ytab097N 14 11 h s = -(1 : ℝ) / s ^ 2 := rfl
theorem Ytab14_12 (h s : ℝ) : Ytab097N 14 12 h s = 0 := rfl
theorem Ytab14_13 (h s : ℝ) : Ytab097N 14 13 h s = (1 : ℝ) := rfl
theorem Ytab14_14 (h s : ℝ) : Ytab097N 14 14 h s = 0 := rfl
theorem Ytab14_15 (h s : ℝ) : Ytab097N 14 15 h s = 0 := rfl
theorem Ytab14_16 (h s : ℝ) : Ytab097N 14 16 h s = 0 := rfl
theorem Ytab14_17 (h s : ℝ) : Ytab097N 14 17 h s = 0 := rfl
theorem Ytab14_18 (h s : ℝ) : Ytab097N 14 18 h s = 0 := rfl
theorem Ytab14_19 (h s : ℝ) : Ytab097N 14 19 h s = 0 := rfl
theorem Ytab14_20 (h s : ℝ) : Ytab097N 14 20 h s = 0 := rfl
theorem Ytab14_21 (h s : ℝ) : Ytab097N 14 21 h s = (1 : ℝ) / h := rfl
theorem Ytab14_22 (h s : ℝ) : Ytab097N 14 22 h s = 0 := rfl
theorem Ytab14_23 (h s : ℝ) : Ytab097N 14 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row14 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 14 j = Ytab097 t 14 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY14, Ytab14_0, Ytab14_1, Ytab14_2, Ytab14_3, Ytab14_4, Ytab14_5, Ytab14_6, Ytab14_7, Ytab14_8, Ytab14_9, Ytab14_10, Ytab14_11, Ytab14_12, Ytab14_13, Ytab14_14, Ytab14_15, Ytab14_16, Ytab14_17, Ytab14_18, Ytab14_19, Ytab14_20, Ytab14_21, Ytab14_22, Ytab14_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY15 : ((15 : Fin 24) : ℕ) = 15 := rfl
theorem Ytab15_0 (h s : ℝ) : Ytab097N 15 0 h s = 0 := rfl
theorem Ytab15_1 (h s : ℝ) : Ytab097N 15 1 h s = 0 := rfl
theorem Ytab15_2 (h s : ℝ) : Ytab097N 15 2 h s = 0 := rfl
theorem Ytab15_3 (h s : ℝ) : Ytab097N 15 3 h s = 0 := rfl
theorem Ytab15_4 (h s : ℝ) : Ytab097N 15 4 h s = -(1 : ℝ) / h := rfl
theorem Ytab15_5 (h s : ℝ) : Ytab097N 15 5 h s = 0 := rfl
theorem Ytab15_6 (h s : ℝ) : Ytab097N 15 6 h s = 0 := rfl
theorem Ytab15_7 (h s : ℝ) : Ytab097N 15 7 h s = 0 := rfl
theorem Ytab15_8 (h s : ℝ) : Ytab097N 15 8 h s = -(1 : ℝ) / h := rfl
theorem Ytab15_9 (h s : ℝ) : Ytab097N 15 9 h s = 0 := rfl
theorem Ytab15_10 (h s : ℝ) : Ytab097N 15 10 h s = 0 := rfl
theorem Ytab15_11 (h s : ℝ) : Ytab097N 15 11 h s = 0 := rfl
theorem Ytab15_12 (h s : ℝ) : Ytab097N 15 12 h s = 0 := rfl
theorem Ytab15_13 (h s : ℝ) : Ytab097N 15 13 h s = 0 := rfl
theorem Ytab15_14 (h s : ℝ) : Ytab097N 15 14 h s = 0 := rfl
theorem Ytab15_15 (h s : ℝ) : Ytab097N 15 15 h s = 0 := rfl
theorem Ytab15_16 (h s : ℝ) : Ytab097N 15 16 h s = 0 := rfl
theorem Ytab15_17 (h s : ℝ) : Ytab097N 15 17 h s = 0 := rfl
theorem Ytab15_18 (h s : ℝ) : Ytab097N 15 18 h s = 0 := rfl
theorem Ytab15_19 (h s : ℝ) : Ytab097N 15 19 h s = 0 := rfl
theorem Ytab15_20 (h s : ℝ) : Ytab097N 15 20 h s = 0 := rfl
theorem Ytab15_21 (h s : ℝ) : Ytab097N 15 21 h s = 0 := rfl
theorem Ytab15_22 (h s : ℝ) : Ytab097N 15 22 h s = 0 := rfl
theorem Ytab15_23 (h s : ℝ) : Ytab097N 15 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row15 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 15 j = Ytab097 t 15 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY15, Ytab15_0, Ytab15_1, Ytab15_2, Ytab15_3, Ytab15_4, Ytab15_5, Ytab15_6, Ytab15_7, Ytab15_8, Ytab15_9, Ytab15_10, Ytab15_11, Ytab15_12, Ytab15_13, Ytab15_14, Ytab15_15, Ytab15_16, Ytab15_17, Ytab15_18, Ytab15_19, Ytab15_20, Ytab15_21, Ytab15_22, Ytab15_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWYRows3098
