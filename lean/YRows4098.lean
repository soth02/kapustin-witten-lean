import SourceCheck096
/- Packet 098, lane C -- ACTUAL Y correspondence, rows (16, 17, 18, 19), universal in `j`.
   Table right-hand sides are PARSED from the frozen 097 `Ytab097N`; none is retyped. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace KWYRows4098

open KWPhysK2096 KWSparse097

theorem fvY16 : ((16 : Fin 24) : ℕ) = 16 := rfl
theorem Ytab16_0 (h s : ℝ) : Ytab097N 16 0 h s = 0 := rfl
theorem Ytab16_1 (h s : ℝ) : Ytab097N 16 1 h s = 0 := rfl
theorem Ytab16_2 (h s : ℝ) : Ytab097N 16 2 h s = 0 := rfl
theorem Ytab16_3 (h s : ℝ) : Ytab097N 16 3 h s = (1 : ℝ) / h := rfl
theorem Ytab16_4 (h s : ℝ) : Ytab097N 16 4 h s = 0 := rfl
theorem Ytab16_5 (h s : ℝ) : Ytab097N 16 5 h s = 0 := rfl
theorem Ytab16_6 (h s : ℝ) : Ytab097N 16 6 h s = 0 := rfl
theorem Ytab16_7 (h s : ℝ) : Ytab097N 16 7 h s = 0 := rfl
theorem Ytab16_8 (h s : ℝ) : Ytab097N 16 8 h s = 0 := rfl
theorem Ytab16_9 (h s : ℝ) : Ytab097N 16 9 h s = 0 := rfl
theorem Ytab16_10 (h s : ℝ) : Ytab097N 16 10 h s = 0 := rfl
theorem Ytab16_11 (h s : ℝ) : Ytab097N 16 11 h s = 0 := rfl
theorem Ytab16_12 (h s : ℝ) : Ytab097N 16 12 h s = 0 := rfl
theorem Ytab16_13 (h s : ℝ) : Ytab097N 16 13 h s = 0 := rfl
theorem Ytab16_14 (h s : ℝ) : Ytab097N 16 14 h s = 0 := rfl
theorem Ytab16_15 (h s : ℝ) : Ytab097N 16 15 h s = 0 := rfl
theorem Ytab16_16 (h s : ℝ) : Ytab097N 16 16 h s = 0 := rfl
theorem Ytab16_17 (h s : ℝ) : Ytab097N 16 17 h s = -(1 : ℝ) := rfl
theorem Ytab16_18 (h s : ℝ) : Ytab097N 16 18 h s = 0 := rfl
theorem Ytab16_19 (h s : ℝ) : Ytab097N 16 19 h s = 0 := rfl
theorem Ytab16_20 (h s : ℝ) : Ytab097N 16 20 h s = 0 := rfl
theorem Ytab16_21 (h s : ℝ) : Ytab097N 16 21 h s = 0 := rfl
theorem Ytab16_22 (h s : ℝ) : Ytab097N 16 22 h s = 0 := rfl
theorem Ytab16_23 (h s : ℝ) : Ytab097N 16 23 h s = -h / s - (1 : ℝ) / (h * s) := rfl

theorem Y096_eq_Ytab097_row16 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 16 j = Ytab097 t 16 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY16, Ytab16_0, Ytab16_1, Ytab16_2, Ytab16_3, Ytab16_4, Ytab16_5, Ytab16_6, Ytab16_7, Ytab16_8, Ytab16_9, Ytab16_10, Ytab16_11, Ytab16_12, Ytab16_13, Ytab16_14, Ytab16_15, Ytab16_16, Ytab16_17, Ytab16_18, Ytab16_19, Ytab16_20, Ytab16_21, Ytab16_22, Ytab16_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY17 : ((17 : Fin 24) : ℕ) = 17 := rfl
theorem Ytab17_0 (h s : ℝ) : Ytab097N 17 0 h s = 0 := rfl
theorem Ytab17_1 (h s : ℝ) : Ytab097N 17 1 h s = 0 := rfl
theorem Ytab17_2 (h s : ℝ) : Ytab097N 17 2 h s = 0 := rfl
theorem Ytab17_3 (h s : ℝ) : Ytab097N 17 3 h s = 0 := rfl
theorem Ytab17_4 (h s : ℝ) : Ytab097N 17 4 h s = 0 := rfl
theorem Ytab17_5 (h s : ℝ) : Ytab097N 17 5 h s = 0 := rfl
theorem Ytab17_6 (h s : ℝ) : Ytab097N 17 6 h s = (1 : ℝ) / h := rfl
theorem Ytab17_7 (h s : ℝ) : Ytab097N 17 7 h s = 0 := rfl
theorem Ytab17_8 (h s : ℝ) : Ytab097N 17 8 h s = 0 := rfl
theorem Ytab17_9 (h s : ℝ) : Ytab097N 17 9 h s = 0 := rfl
theorem Ytab17_10 (h s : ℝ) : Ytab097N 17 10 h s = 0 := rfl
theorem Ytab17_11 (h s : ℝ) : Ytab097N 17 11 h s = 0 := rfl
theorem Ytab17_12 (h s : ℝ) : Ytab097N 17 12 h s = 0 := rfl
theorem Ytab17_13 (h s : ℝ) : Ytab097N 17 13 h s = 0 := rfl
theorem Ytab17_14 (h s : ℝ) : Ytab097N 17 14 h s = 0 := rfl
theorem Ytab17_15 (h s : ℝ) : Ytab097N 17 15 h s = 0 := rfl
theorem Ytab17_16 (h s : ℝ) : Ytab097N 17 16 h s = (1 : ℝ) := rfl
theorem Ytab17_17 (h s : ℝ) : Ytab097N 17 17 h s = 0 := rfl
theorem Ytab17_18 (h s : ℝ) : Ytab097N 17 18 h s = 0 := rfl
theorem Ytab17_19 (h s : ℝ) : Ytab097N 17 19 h s = 0 := rfl
theorem Ytab17_20 (h s : ℝ) : Ytab097N 17 20 h s = 0 := rfl
theorem Ytab17_21 (h s : ℝ) : Ytab097N 17 21 h s = 0 := rfl
theorem Ytab17_22 (h s : ℝ) : Ytab097N 17 22 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab17_23 (h s : ℝ) : Ytab097N 17 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row17 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 17 j = Ytab097 t 17 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY17, Ytab17_0, Ytab17_1, Ytab17_2, Ytab17_3, Ytab17_4, Ytab17_5, Ytab17_6, Ytab17_7, Ytab17_8, Ytab17_9, Ytab17_10, Ytab17_11, Ytab17_12, Ytab17_13, Ytab17_14, Ytab17_15, Ytab17_16, Ytab17_17, Ytab17_18, Ytab17_19, Ytab17_20, Ytab17_21, Ytab17_22, Ytab17_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY18 : ((18 : Fin 24) : ℕ) = 18 := rfl
theorem Ytab18_0 (h s : ℝ) : Ytab097N 18 0 h s = 0 := rfl
theorem Ytab18_1 (h s : ℝ) : Ytab097N 18 1 h s = 0 := rfl
theorem Ytab18_2 (h s : ℝ) : Ytab097N 18 2 h s = 0 := rfl
theorem Ytab18_3 (h s : ℝ) : Ytab097N 18 3 h s = 0 := rfl
theorem Ytab18_4 (h s : ℝ) : Ytab097N 18 4 h s = 0 := rfl
theorem Ytab18_5 (h s : ℝ) : Ytab097N 18 5 h s = -(1 : ℝ) / h := rfl
theorem Ytab18_6 (h s : ℝ) : Ytab097N 18 6 h s = 0 := rfl
theorem Ytab18_7 (h s : ℝ) : Ytab097N 18 7 h s = (1 : ℝ) / h := rfl
theorem Ytab18_8 (h s : ℝ) : Ytab097N 18 8 h s = 0 := rfl
theorem Ytab18_9 (h s : ℝ) : Ytab097N 18 9 h s = 0 := rfl
theorem Ytab18_10 (h s : ℝ) : Ytab097N 18 10 h s = 0 := rfl
theorem Ytab18_11 (h s : ℝ) : Ytab097N 18 11 h s = 0 := rfl
theorem Ytab18_12 (h s : ℝ) : Ytab097N 18 12 h s = 0 := rfl
theorem Ytab18_13 (h s : ℝ) : Ytab097N 18 13 h s = 0 := rfl
theorem Ytab18_14 (h s : ℝ) : Ytab097N 18 14 h s = 0 := rfl
theorem Ytab18_15 (h s : ℝ) : Ytab097N 18 15 h s = 0 := rfl
theorem Ytab18_16 (h s : ℝ) : Ytab097N 18 16 h s = 0 := rfl
theorem Ytab18_17 (h s : ℝ) : Ytab097N 18 17 h s = 0 := rfl
theorem Ytab18_18 (h s : ℝ) : Ytab097N 18 18 h s = 0 := rfl
theorem Ytab18_19 (h s : ℝ) : Ytab097N 18 19 h s = 0 := rfl
theorem Ytab18_20 (h s : ℝ) : Ytab097N 18 20 h s = 0 := rfl
theorem Ytab18_21 (h s : ℝ) : Ytab097N 18 21 h s = 0 := rfl
theorem Ytab18_22 (h s : ℝ) : Ytab097N 18 22 h s = 0 := rfl
theorem Ytab18_23 (h s : ℝ) : Ytab097N 18 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row18 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 18 j = Ytab097 t 18 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY18, Ytab18_0, Ytab18_1, Ytab18_2, Ytab18_3, Ytab18_4, Ytab18_5, Ytab18_6, Ytab18_7, Ytab18_8, Ytab18_9, Ytab18_10, Ytab18_11, Ytab18_12, Ytab18_13, Ytab18_14, Ytab18_15, Ytab18_16, Ytab18_17, Ytab18_18, Ytab18_19, Ytab18_20, Ytab18_21, Ytab18_22, Ytab18_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY19 : ((19 : Fin 24) : ℕ) = 19 := rfl
theorem Ytab19_0 (h s : ℝ) : Ytab097N 19 0 h s = 0 := rfl
theorem Ytab19_1 (h s : ℝ) : Ytab097N 19 1 h s = 0 := rfl
theorem Ytab19_2 (h s : ℝ) : Ytab097N 19 2 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab19_3 (h s : ℝ) : Ytab097N 19 3 h s = 0 := rfl
theorem Ytab19_4 (h s : ℝ) : Ytab097N 19 4 h s = 0 := rfl
theorem Ytab19_5 (h s : ℝ) : Ytab097N 19 5 h s = 0 := rfl
theorem Ytab19_6 (h s : ℝ) : Ytab097N 19 6 h s = -(1 : ℝ) / h := rfl
theorem Ytab19_7 (h s : ℝ) : Ytab097N 19 7 h s = 0 := rfl
theorem Ytab19_8 (h s : ℝ) : Ytab097N 19 8 h s = 0 := rfl
theorem Ytab19_9 (h s : ℝ) : Ytab097N 19 9 h s = 0 := rfl
theorem Ytab19_10 (h s : ℝ) : Ytab097N 19 10 h s = 0 := rfl
theorem Ytab19_11 (h s : ℝ) : Ytab097N 19 11 h s = 0 := rfl
theorem Ytab19_12 (h s : ℝ) : Ytab097N 19 12 h s = 0 := rfl
theorem Ytab19_13 (h s : ℝ) : Ytab097N 19 13 h s = 0 := rfl
theorem Ytab19_14 (h s : ℝ) : Ytab097N 19 14 h s = 0 := rfl
theorem Ytab19_15 (h s : ℝ) : Ytab097N 19 15 h s = 0 := rfl
theorem Ytab19_16 (h s : ℝ) : Ytab097N 19 16 h s = 0 := rfl
theorem Ytab19_17 (h s : ℝ) : Ytab097N 19 17 h s = 0 := rfl
theorem Ytab19_18 (h s : ℝ) : Ytab097N 19 18 h s = 0 := rfl
theorem Ytab19_19 (h s : ℝ) : Ytab097N 19 19 h s = 0 := rfl
theorem Ytab19_20 (h s : ℝ) : Ytab097N 19 20 h s = -(1 : ℝ) := rfl
theorem Ytab19_21 (h s : ℝ) : Ytab097N 19 21 h s = 0 := rfl
theorem Ytab19_22 (h s : ℝ) : Ytab097N 19 22 h s = 0 := rfl
theorem Ytab19_23 (h s : ℝ) : Ytab097N 19 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row19 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 19 j = Ytab097 t 19 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY19, Ytab19_0, Ytab19_1, Ytab19_2, Ytab19_3, Ytab19_4, Ytab19_5, Ytab19_6, Ytab19_7, Ytab19_8, Ytab19_9, Ytab19_10, Ytab19_11, Ytab19_12, Ytab19_13, Ytab19_14, Ytab19_15, Ytab19_16, Ytab19_17, Ytab19_18, Ytab19_19, Ytab19_20, Ytab19_21, Ytab19_22, Ytab19_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWYRows4098
