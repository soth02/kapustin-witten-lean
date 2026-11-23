import SourceCheck096
/- Packet 098, lane C -- ACTUAL Y correspondence, rows (20, 21, 22, 23), universal in `j`.
   Table right-hand sides are PARSED from the frozen 097 `Ytab097N`; none is retyped. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace KWYRows5098

open KWPhysK2096 KWSparse097

theorem fvY20 : ((20 : Fin 24) : ℕ) = 20 := rfl
theorem Ytab20_0 (h s : ℝ) : Ytab097N 20 0 h s = 0 := rfl
theorem Ytab20_1 (h s : ℝ) : Ytab097N 20 1 h s = -h / s - (1 : ℝ) / (h * s) := rfl
theorem Ytab20_2 (h s : ℝ) : Ytab097N 20 2 h s = 0 := rfl
theorem Ytab20_3 (h s : ℝ) : Ytab097N 20 3 h s = (1 : ℝ) / h := rfl
theorem Ytab20_4 (h s : ℝ) : Ytab097N 20 4 h s = 0 := rfl
theorem Ytab20_5 (h s : ℝ) : Ytab097N 20 5 h s = 0 := rfl
theorem Ytab20_6 (h s : ℝ) : Ytab097N 20 6 h s = 0 := rfl
theorem Ytab20_7 (h s : ℝ) : Ytab097N 20 7 h s = 0 := rfl
theorem Ytab20_8 (h s : ℝ) : Ytab097N 20 8 h s = 0 := rfl
theorem Ytab20_9 (h s : ℝ) : Ytab097N 20 9 h s = 0 := rfl
theorem Ytab20_10 (h s : ℝ) : Ytab097N 20 10 h s = 0 := rfl
theorem Ytab20_11 (h s : ℝ) : Ytab097N 20 11 h s = 0 := rfl
theorem Ytab20_12 (h s : ℝ) : Ytab097N 20 12 h s = 0 := rfl
theorem Ytab20_13 (h s : ℝ) : Ytab097N 20 13 h s = 0 := rfl
theorem Ytab20_14 (h s : ℝ) : Ytab097N 20 14 h s = 0 := rfl
theorem Ytab20_15 (h s : ℝ) : Ytab097N 20 15 h s = 0 := rfl
theorem Ytab20_16 (h s : ℝ) : Ytab097N 20 16 h s = 0 := rfl
theorem Ytab20_17 (h s : ℝ) : Ytab097N 20 17 h s = 0 := rfl
theorem Ytab20_18 (h s : ℝ) : Ytab097N 20 18 h s = 0 := rfl
theorem Ytab20_19 (h s : ℝ) : Ytab097N 20 19 h s = (1 : ℝ) := rfl
theorem Ytab20_20 (h s : ℝ) : Ytab097N 20 20 h s = 0 := rfl
theorem Ytab20_21 (h s : ℝ) : Ytab097N 20 21 h s = 0 := rfl
theorem Ytab20_22 (h s : ℝ) : Ytab097N 20 22 h s = 0 := rfl
theorem Ytab20_23 (h s : ℝ) : Ytab097N 20 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row20 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 20 j = Ytab097 t 20 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY20, Ytab20_0, Ytab20_1, Ytab20_2, Ytab20_3, Ytab20_4, Ytab20_5, Ytab20_6, Ytab20_7, Ytab20_8, Ytab20_9, Ytab20_10, Ytab20_11, Ytab20_12, Ytab20_13, Ytab20_14, Ytab20_15, Ytab20_16, Ytab20_17, Ytab20_18, Ytab20_19, Ytab20_20, Ytab20_21, Ytab20_22, Ytab20_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY21 : ((21 : Fin 24) : ℕ) = 21 := rfl
theorem Ytab21_0 (h s : ℝ) : Ytab097N 21 0 h s = (1 : ℝ) / s ^ 2 := rfl
theorem Ytab21_1 (h s : ℝ) : Ytab097N 21 1 h s = 0 := rfl
theorem Ytab21_2 (h s : ℝ) : Ytab097N 21 2 h s = 0 := rfl
theorem Ytab21_3 (h s : ℝ) : Ytab097N 21 3 h s = 0 := rfl
theorem Ytab21_4 (h s : ℝ) : Ytab097N 21 4 h s = 0 := rfl
theorem Ytab21_5 (h s : ℝ) : Ytab097N 21 5 h s = 0 := rfl
theorem Ytab21_6 (h s : ℝ) : Ytab097N 21 6 h s = 0 := rfl
theorem Ytab21_7 (h s : ℝ) : Ytab097N 21 7 h s = 0 := rfl
theorem Ytab21_8 (h s : ℝ) : Ytab097N 21 8 h s = 0 := rfl
theorem Ytab21_9 (h s : ℝ) : Ytab097N 21 9 h s = 0 := rfl
theorem Ytab21_10 (h s : ℝ) : Ytab097N 21 10 h s = -(1 : ℝ) / h := rfl
theorem Ytab21_11 (h s : ℝ) : Ytab097N 21 11 h s = 0 := rfl
theorem Ytab21_12 (h s : ℝ) : Ytab097N 21 12 h s = 0 := rfl
theorem Ytab21_13 (h s : ℝ) : Ytab097N 21 13 h s = 0 := rfl
theorem Ytab21_14 (h s : ℝ) : Ytab097N 21 14 h s = (1 : ℝ) / h := rfl
theorem Ytab21_15 (h s : ℝ) : Ytab097N 21 15 h s = 0 := rfl
theorem Ytab21_16 (h s : ℝ) : Ytab097N 21 16 h s = 0 := rfl
theorem Ytab21_17 (h s : ℝ) : Ytab097N 21 17 h s = 0 := rfl
theorem Ytab21_18 (h s : ℝ) : Ytab097N 21 18 h s = 0 := rfl
theorem Ytab21_19 (h s : ℝ) : Ytab097N 21 19 h s = 0 := rfl
theorem Ytab21_20 (h s : ℝ) : Ytab097N 21 20 h s = 0 := rfl
theorem Ytab21_21 (h s : ℝ) : Ytab097N 21 21 h s = 0 := rfl
theorem Ytab21_22 (h s : ℝ) : Ytab097N 21 22 h s = 0 := rfl
theorem Ytab21_23 (h s : ℝ) : Ytab097N 21 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row21 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 21 j = Ytab097 t 21 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY21, Ytab21_0, Ytab21_1, Ytab21_2, Ytab21_3, Ytab21_4, Ytab21_5, Ytab21_6, Ytab21_7, Ytab21_8, Ytab21_9, Ytab21_10, Ytab21_11, Ytab21_12, Ytab21_13, Ytab21_14, Ytab21_15, Ytab21_16, Ytab21_17, Ytab21_18, Ytab21_19, Ytab21_20, Ytab21_21, Ytab21_22, Ytab21_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY22 : ((22 : Fin 24) : ℕ) = 22 := rfl
theorem Ytab22_0 (h s : ℝ) : Ytab097N 22 0 h s = 0 := rfl
theorem Ytab22_1 (h s : ℝ) : Ytab097N 22 1 h s = (1 : ℝ) / s ^ 2 := rfl
theorem Ytab22_2 (h s : ℝ) : Ytab097N 22 2 h s = 0 := rfl
theorem Ytab22_3 (h s : ℝ) : Ytab097N 22 3 h s = 0 := rfl
theorem Ytab22_4 (h s : ℝ) : Ytab097N 22 4 h s = 0 := rfl
theorem Ytab22_5 (h s : ℝ) : Ytab097N 22 5 h s = 0 := rfl
theorem Ytab22_6 (h s : ℝ) : Ytab097N 22 6 h s = 0 := rfl
theorem Ytab22_7 (h s : ℝ) : Ytab097N 22 7 h s = 0 := rfl
theorem Ytab22_8 (h s : ℝ) : Ytab097N 22 8 h s = 0 := rfl
theorem Ytab22_9 (h s : ℝ) : Ytab097N 22 9 h s = (1 : ℝ) / h := rfl
theorem Ytab22_10 (h s : ℝ) : Ytab097N 22 10 h s = 0 := rfl
theorem Ytab22_11 (h s : ℝ) : Ytab097N 22 11 h s = 0 := rfl
theorem Ytab22_12 (h s : ℝ) : Ytab097N 22 12 h s = 0 := rfl
theorem Ytab22_13 (h s : ℝ) : Ytab097N 22 13 h s = 0 := rfl
theorem Ytab22_14 (h s : ℝ) : Ytab097N 22 14 h s = 0 := rfl
theorem Ytab22_15 (h s : ℝ) : Ytab097N 22 15 h s = 0 := rfl
theorem Ytab22_16 (h s : ℝ) : Ytab097N 22 16 h s = 0 := rfl
theorem Ytab22_17 (h s : ℝ) : Ytab097N 22 17 h s = h / s + (1 : ℝ) / (h * s) := rfl
theorem Ytab22_18 (h s : ℝ) : Ytab097N 22 18 h s = 0 := rfl
theorem Ytab22_19 (h s : ℝ) : Ytab097N 22 19 h s = 0 := rfl
theorem Ytab22_20 (h s : ℝ) : Ytab097N 22 20 h s = 0 := rfl
theorem Ytab22_21 (h s : ℝ) : Ytab097N 22 21 h s = 0 := rfl
theorem Ytab22_22 (h s : ℝ) : Ytab097N 22 22 h s = 0 := rfl
theorem Ytab22_23 (h s : ℝ) : Ytab097N 22 23 h s = -(1 : ℝ) := rfl

theorem Y096_eq_Ytab097_row22 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 22 j = Ytab097 t 22 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY22, Ytab22_0, Ytab22_1, Ytab22_2, Ytab22_3, Ytab22_4, Ytab22_5, Ytab22_6, Ytab22_7, Ytab22_8, Ytab22_9, Ytab22_10, Ytab22_11, Ytab22_12, Ytab22_13, Ytab22_14, Ytab22_15, Ytab22_16, Ytab22_17, Ytab22_18, Ytab22_19, Ytab22_20, Ytab22_21, Ytab22_22, Ytab22_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

theorem fvY23 : ((23 : Fin 24) : ℕ) = 23 := rfl
theorem Ytab23_0 (h s : ℝ) : Ytab097N 23 0 h s = 0 := rfl
theorem Ytab23_1 (h s : ℝ) : Ytab097N 23 1 h s = 0 := rfl
theorem Ytab23_2 (h s : ℝ) : Ytab097N 23 2 h s = (1 : ℝ) / s ^ 2 := rfl
theorem Ytab23_3 (h s : ℝ) : Ytab097N 23 3 h s = 0 := rfl
theorem Ytab23_4 (h s : ℝ) : Ytab097N 23 4 h s = 0 := rfl
theorem Ytab23_5 (h s : ℝ) : Ytab097N 23 5 h s = 0 := rfl
theorem Ytab23_6 (h s : ℝ) : Ytab097N 23 6 h s = 0 := rfl
theorem Ytab23_7 (h s : ℝ) : Ytab097N 23 7 h s = 0 := rfl
theorem Ytab23_8 (h s : ℝ) : Ytab097N 23 8 h s = 0 := rfl
theorem Ytab23_9 (h s : ℝ) : Ytab097N 23 9 h s = 0 := rfl
theorem Ytab23_10 (h s : ℝ) : Ytab097N 23 10 h s = 0 := rfl
theorem Ytab23_11 (h s : ℝ) : Ytab097N 23 11 h s = 0 := rfl
theorem Ytab23_12 (h s : ℝ) : Ytab097N 23 12 h s = -(1 : ℝ) / h := rfl
theorem Ytab23_13 (h s : ℝ) : Ytab097N 23 13 h s = 0 := rfl
theorem Ytab23_14 (h s : ℝ) : Ytab097N 23 14 h s = 0 := rfl
theorem Ytab23_15 (h s : ℝ) : Ytab097N 23 15 h s = 0 := rfl
theorem Ytab23_16 (h s : ℝ) : Ytab097N 23 16 h s = -h / s - (1 : ℝ) / (h * s) := rfl
theorem Ytab23_17 (h s : ℝ) : Ytab097N 23 17 h s = 0 := rfl
theorem Ytab23_18 (h s : ℝ) : Ytab097N 23 18 h s = 0 := rfl
theorem Ytab23_19 (h s : ℝ) : Ytab097N 23 19 h s = 0 := rfl
theorem Ytab23_20 (h s : ℝ) : Ytab097N 23 20 h s = 0 := rfl
theorem Ytab23_21 (h s : ℝ) : Ytab097N 23 21 h s = 0 := rfl
theorem Ytab23_22 (h s : ℝ) : Ytab097N 23 22 h s = (1 : ℝ) := rfl
theorem Ytab23_23 (h s : ℝ) : Ytab097N 23 23 h s = 0 := rfl

theorem Y096_eq_Ytab097_row23 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (j : Fin 24) :
    Y096 t 23 j = Ytab097 t 23 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
  have hinv : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hne : t ≠ 0 := ne_of_gt h0
  rw [Ytab097_def]
  fin_cases j <;>
    simp only [Y096, matD096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_D055_0, KWSrcCheck096.src_D055_1, KWSrcCheck096.src_D055_2, KWSrcCheck096.src_D055_3, KWSrcCheck096.src_D055_4, KWSrcCheck096.src_D055_5, KWSrcCheck096.src_D055_6, KWSrcCheck096.src_D055_7, KWSrcCheck096.src_D055_8, KWSrcCheck096.src_D055_9, KWSrcCheck096.src_D055_10, KWSrcCheck096.src_D055_11, KWSrcCheck096.src_D055_12, KWSrcCheck096.src_D055_13, KWSrcCheck096.src_D055_14, KWSrcCheck096.src_D055_15, KWSrcCheck096.src_D055_16, KWSrcCheck096.src_D055_17, KWSrcCheck096.src_D055_18, KWSrcCheck096.src_D055_19, KWSrcCheck096.src_D055_20, KWSrcCheck096.src_D055_21, KWSrcCheck096.src_D055_22, KWSrcCheck096.src_D055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, hsq, fvY23, Ytab23_0, Ytab23_1, Ytab23_2, Ytab23_3, Ytab23_4, Ytab23_5, Ytab23_6, Ytab23_7, Ytab23_8, Ytab23_9, Ytab23_10, Ytab23_11, Ytab23_12, Ytab23_13, Ytab23_14, Ytab23_15, Ytab23_16, Ytab23_17, Ytab23_18, Ytab23_19, Ytab23_20, Ytab23_21, Ytab23_22, Ytab23_23] <;>
    (try field_simp) <;> (try ring_nf) <;> (try rw [hsq]) <;> (try ring) <;> (try rfl) <;>
    (try rw [mul_right_comm, hinv, one_mul]) <;> (try field_simp) <;> (try ring_nf) <;>
    (try rw [hsq]) <;> (try ring) <;> (try rfl)

end KWYRows5098
