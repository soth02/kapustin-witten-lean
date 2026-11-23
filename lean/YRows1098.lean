import SourceCheck096
/- Packet 098, lane C -- ACTUAL Y correspondence, rows (4, 5, 6, 7), universal in `j`.
   Table right-hand sides are PARSED from the frozen 097 `Ytab097N`; none is retyped. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace KWYRows1098

open KWPhysK2096 KWSparse097

theorem fvY4 : ((4 : Fin 24) : ℕ) = 4 := rfl
theorem Ytab4_0 (h s : ℝ) : Ytab097N 4 0 h s = 0 := rfl
theorem Ytab4_1 (h s : ℝ) : Ytab097N 4 1 h s = 0 := rfl
theorem Ytab4_2 (h s : ℝ) : Ytab097N 4 2 h s = 0 := rfl
theorem Ytab4_3 (h s : ℝ) : Ytab097N 4 3 h s = 0 := rfl
theorem Ytab4_4 (h s : ℝ) : Ytab097N 4 4 h s = 0 := rfl
theorem Ytab4_5 (h s : ℝ) : Ytab097N 4 5 h s = -(1 : ℝ) := rfl
theorem Ytab4_6 (h s : ℝ) : Ytab097N 4 6 h s = 0 := rfl
theorem Ytab4_7 (h s : ℝ) : Ytab097N 4 7 h s = 0 := rfl
theorem Ytab4_8 (h s : ℝ) : Ytab097N 4 8 h s = 0 := rfl
theorem Ytab4_9 (h s : ℝ) : Ytab097N 4 9 h s = 0 := rfl
theorem Ytab4_10 (h s : ℝ) : Ytab097N 4 10 h s = 0 := rfl
theorem Ytab4_11 (h s : ℝ) : Ytab097N 4 11 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab4_12 (h s : ℝ) : Ytab097N 4 12 h s = 0 := rfl
theorem Ytab4_13 (h s : ℝ) : Ytab097N 4 13 h s = 0 := rfl
theorem Ytab4_14 (h s : ℝ) : Ytab097N 4 14 h s = 0 := rfl
theorem Ytab4_15 (h s : ℝ) : Ytab097N 4 15 h s = -(1 : ℝ) / h := rfl
theorem Ytab4_16 (h s : ℝ) : Ytab097N 4 16 h s = 0 := rfl
theorem Ytab4_17 (h s : ℝ) : Ytab097N 4 17 h s = 0 := rfl
theorem Ytab4_18 (h s : ℝ) : Ytab097N 4 18 h s = 0 := rfl
theorem Ytab4_19 (h s : ℝ) : Ytab097N 4 19 h s = 0 := rfl
theorem Ytab4_20 (h s : ℝ) : Ytab097N 4 20 h s = 0 := rfl
theorem Ytab4_21 (h s : ℝ) : Ytab097N 4 21 h s = 0 := rfl
theorem Ytab4_22 (h s : ℝ) : Ytab097N 4 22 h s = 0 := rfl
theorem Ytab4_23 (h s : ℝ) : Ytab097N 4 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row4 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 4 j = Ytab097 t 4 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY4, Ytab4_0, Ytab4_1, Ytab4_2, Ytab4_3, Ytab4_4, Ytab4_5, Ytab4_6, Ytab4_7, Ytab4_8, Ytab4_9, Ytab4_10, Ytab4_11, Ytab4_12, Ytab4_13, Ytab4_14, Ytab4_15, Ytab4_16, Ytab4_17, Ytab4_18, Ytab4_19, Ytab4_20, Ytab4_21, Ytab4_22, Ytab4_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY5 : ((5 : Fin 24) : ℕ) = 5 := rfl
theorem Ytab5_0 (h s : ℝ) : Ytab097N 5 0 h s = 0 := rfl
theorem Ytab5_1 (h s : ℝ) : Ytab097N 5 1 h s = 0 := rfl
theorem Ytab5_2 (h s : ℝ) : Ytab097N 5 2 h s = 0 := rfl
theorem Ytab5_3 (h s : ℝ) : Ytab097N 5 3 h s = 0 := rfl
theorem Ytab5_4 (h s : ℝ) : Ytab097N 5 4 h s = (1 : ℝ) := rfl
theorem Ytab5_5 (h s : ℝ) : Ytab097N 5 5 h s = 0 := rfl
theorem Ytab5_6 (h s : ℝ) : Ytab097N 5 6 h s = 0 := rfl
theorem Ytab5_7 (h s : ℝ) : Ytab097N 5 7 h s = 0 := rfl
theorem Ytab5_8 (h s : ℝ) : Ytab097N 5 8 h s = 0 := rfl
theorem Ytab5_9 (h s : ℝ) : Ytab097N 5 9 h s = 0 := rfl
theorem Ytab5_10 (h s : ℝ) : Ytab097N 5 10 h s = -h / s - (1 : ℝ) / (h * s) := rfl
theorem Ytab5_11 (h s : ℝ) : Ytab097N 5 11 h s = 0 := rfl
theorem Ytab5_12 (h s : ℝ) : Ytab097N 5 12 h s = 0 := rfl
theorem Ytab5_13 (h s : ℝ) : Ytab097N 5 13 h s = 0 := rfl
theorem Ytab5_14 (h s : ℝ) : Ytab097N 5 14 h s = 0 := rfl
theorem Ytab5_15 (h s : ℝ) : Ytab097N 5 15 h s = 0 := rfl
theorem Ytab5_16 (h s : ℝ) : Ytab097N 5 16 h s = 0 := rfl
theorem Ytab5_17 (h s : ℝ) : Ytab097N 5 17 h s = 0 := rfl
theorem Ytab5_18 (h s : ℝ) : Ytab097N 5 18 h s = -(1 : ℝ) / h := rfl
theorem Ytab5_19 (h s : ℝ) : Ytab097N 5 19 h s = 0 := rfl
theorem Ytab5_20 (h s : ℝ) : Ytab097N 5 20 h s = 0 := rfl
theorem Ytab5_21 (h s : ℝ) : Ytab097N 5 21 h s = 0 := rfl
theorem Ytab5_22 (h s : ℝ) : Ytab097N 5 22 h s = 0 := rfl
theorem Ytab5_23 (h s : ℝ) : Ytab097N 5 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row5 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 5 j = Ytab097 t 5 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY5, Ytab5_0, Ytab5_1, Ytab5_2, Ytab5_3, Ytab5_4, Ytab5_5, Ytab5_6, Ytab5_7, Ytab5_8, Ytab5_9, Ytab5_10, Ytab5_11, Ytab5_12, Ytab5_13, Ytab5_14, Ytab5_15, Ytab5_16, Ytab5_17, Ytab5_18, Ytab5_19, Ytab5_20, Ytab5_21, Ytab5_22, Ytab5_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY6 : ((6 : Fin 24) : ℕ) = 6 := rfl
theorem Ytab6_0 (h s : ℝ) : Ytab097N 6 0 h s = 0 := rfl
theorem Ytab6_1 (h s : ℝ) : Ytab097N 6 1 h s = 0 := rfl
theorem Ytab6_2 (h s : ℝ) : Ytab097N 6 2 h s = 0 := rfl
theorem Ytab6_3 (h s : ℝ) : Ytab097N 6 3 h s = 0 := rfl
theorem Ytab6_4 (h s : ℝ) : Ytab097N 6 4 h s = 0 := rfl
theorem Ytab6_5 (h s : ℝ) : Ytab097N 6 5 h s = 0 := rfl
theorem Ytab6_6 (h s : ℝ) : Ytab097N 6 6 h s = 0 := rfl
theorem Ytab6_7 (h s : ℝ) : Ytab097N 6 7 h s = 0 := rfl
theorem Ytab6_8 (h s : ℝ) : Ytab097N 6 8 h s = 0 := rfl
theorem Ytab6_9 (h s : ℝ) : Ytab097N 6 9 h s = 0 := rfl
theorem Ytab6_10 (h s : ℝ) : Ytab097N 6 10 h s = 0 := rfl
theorem Ytab6_11 (h s : ℝ) : Ytab097N 6 11 h s = 0 := rfl
theorem Ytab6_12 (h s : ℝ) : Ytab097N 6 12 h s = 0 := rfl
theorem Ytab6_13 (h s : ℝ) : Ytab097N 6 13 h s = 0 := rfl
theorem Ytab6_14 (h s : ℝ) : Ytab097N 6 14 h s = 0 := rfl
theorem Ytab6_15 (h s : ℝ) : Ytab097N 6 15 h s = 0 := rfl
theorem Ytab6_16 (h s : ℝ) : Ytab097N 6 16 h s = 0 := rfl
theorem Ytab6_17 (h s : ℝ) : Ytab097N 6 17 h s = (1 : ℝ) / h := rfl
theorem Ytab6_18 (h s : ℝ) : Ytab097N 6 18 h s = 0 := rfl
theorem Ytab6_19 (h s : ℝ) : Ytab097N 6 19 h s = -(1 : ℝ) / h := rfl
theorem Ytab6_20 (h s : ℝ) : Ytab097N 6 20 h s = 0 := rfl
theorem Ytab6_21 (h s : ℝ) : Ytab097N 6 21 h s = 0 := rfl
theorem Ytab6_22 (h s : ℝ) : Ytab097N 6 22 h s = 0 := rfl
theorem Ytab6_23 (h s : ℝ) : Ytab097N 6 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row6 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 6 j = Ytab097 t 6 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY6, Ytab6_0, Ytab6_1, Ytab6_2, Ytab6_3, Ytab6_4, Ytab6_5, Ytab6_6, Ytab6_7, Ytab6_8, Ytab6_9, Ytab6_10, Ytab6_11, Ytab6_12, Ytab6_13, Ytab6_14, Ytab6_15, Ytab6_16, Ytab6_17, Ytab6_18, Ytab6_19, Ytab6_20, Ytab6_21, Ytab6_22, Ytab6_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY7 : ((7 : Fin 24) : ℕ) = 7 := rfl
theorem Ytab7_0 (h s : ℝ) : Ytab097N 7 0 h s = 0 := rfl
theorem Ytab7_1 (h s : ℝ) : Ytab097N 7 1 h s = 0 := rfl
theorem Ytab7_2 (h s : ℝ) : Ytab097N 7 2 h s = 0 := rfl
theorem Ytab7_3 (h s : ℝ) : Ytab097N 7 3 h s = 0 := rfl
theorem Ytab7_4 (h s : ℝ) : Ytab097N 7 4 h s = 0 := rfl
theorem Ytab7_5 (h s : ℝ) : Ytab097N 7 5 h s = 0 := rfl
theorem Ytab7_6 (h s : ℝ) : Ytab097N 7 6 h s = 0 := rfl
theorem Ytab7_7 (h s : ℝ) : Ytab097N 7 7 h s = 0 := rfl
theorem Ytab7_8 (h s : ℝ) : Ytab097N 7 8 h s = -(1 : ℝ) := rfl
theorem Ytab7_9 (h s : ℝ) : Ytab097N 7 9 h s = 0 := rfl
theorem Ytab7_10 (h s : ℝ) : Ytab097N 7 10 h s = 0 := rfl
theorem Ytab7_11 (h s : ℝ) : Ytab097N 7 11 h s = 0 := rfl
theorem Ytab7_12 (h s : ℝ) : Ytab097N 7 12 h s = 0 := rfl
theorem Ytab7_13 (h s : ℝ) : Ytab097N 7 13 h s = 0 := rfl
theorem Ytab7_14 (h s : ℝ) : Ytab097N 7 14 h s = -h / s - (1 : ℝ) / (h * s) := rfl
theorem Ytab7_15 (h s : ℝ) : Ytab097N 7 15 h s = 0 := rfl
theorem Ytab7_16 (h s : ℝ) : Ytab097N 7 16 h s = 0 := rfl
theorem Ytab7_17 (h s : ℝ) : Ytab097N 7 17 h s = 0 := rfl
theorem Ytab7_18 (h s : ℝ) : Ytab097N 7 18 h s = (1 : ℝ) / h := rfl
theorem Ytab7_19 (h s : ℝ) : Ytab097N 7 19 h s = 0 := rfl
theorem Ytab7_20 (h s : ℝ) : Ytab097N 7 20 h s = 0 := rfl
theorem Ytab7_21 (h s : ℝ) : Ytab097N 7 21 h s = 0 := rfl
theorem Ytab7_22 (h s : ℝ) : Ytab097N 7 22 h s = 0 := rfl
theorem Ytab7_23 (h s : ℝ) : Ytab097N 7 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row7 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 7 j = Ytab097 t 7 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY7, Ytab7_0, Ytab7_1, Ytab7_2, Ytab7_3, Ytab7_4, Ytab7_5, Ytab7_6, Ytab7_7, Ytab7_8, Ytab7_9, Ytab7_10, Ytab7_11, Ytab7_12, Ytab7_13, Ytab7_14, Ytab7_15, Ytab7_16, Ytab7_17, Ytab7_18, Ytab7_19, Ytab7_20, Ytab7_21, Ytab7_22, Ytab7_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWYRows1098
