import SourceCheck096
/- Packet 097, lane B -- ACTUAL Z correspondence, rows [17, 18, 19, 20], universal in `j`. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KWCoupF097

open KWPhysK2096 KWSparse097

theorem fv17 : ((17 : Fin 24) : ℕ) = 17 := rfl
theorem ztab17_0 (h s : ℝ) : Ztab097N 17 0 h s = 0 := rfl
theorem ztab17_1 (h s : ℝ) : Ztab097N 17 1 h s = 0 := rfl
theorem ztab17_2 (h s : ℝ) : Ztab097N 17 2 h s = h / s := rfl
theorem ztab17_3 (h s : ℝ) : Ztab097N 17 3 h s = 0 := rfl
theorem ztab17_4 (h s : ℝ) : Ztab097N 17 4 h s = 0 := rfl
theorem ztab17_5 (h s : ℝ) : Ztab097N 17 5 h s = 0 := rfl
theorem ztab17_6 (h s : ℝ) : Ztab097N 17 6 h s = 0 := rfl
theorem ztab17_7 (h s : ℝ) : Ztab097N 17 7 h s = 0 := rfl
theorem ztab17_8 (h s : ℝ) : Ztab097N 17 8 h s = 0 := rfl
theorem ztab17_9 (h s : ℝ) : Ztab097N 17 9 h s = 0 := rfl
theorem ztab17_10 (h s : ℝ) : Ztab097N 17 10 h s = 0 := rfl
theorem ztab17_11 (h s : ℝ) : Ztab097N 17 11 h s = 0 := rfl
theorem ztab17_12 (h s : ℝ) : Ztab097N 17 12 h s = 0 := rfl
theorem ztab17_13 (h s : ℝ) : Ztab097N 17 13 h s = 0 := rfl
theorem ztab17_14 (h s : ℝ) : Ztab097N 17 14 h s = 0 := rfl
theorem ztab17_15 (h s : ℝ) : Ztab097N 17 15 h s = 0 := rfl
theorem ztab17_16 (h s : ℝ) : Ztab097N 17 16 h s = 0 := rfl
theorem ztab17_17 (h s : ℝ) : Ztab097N 17 17 h s = 0 := rfl
theorem ztab17_18 (h s : ℝ) : Ztab097N 17 18 h s = 0 := rfl
theorem ztab17_19 (h s : ℝ) : Ztab097N 17 19 h s = 0 := rfl
theorem ztab17_20 (h s : ℝ) : Ztab097N 17 20 h s = -(1 : ℝ) := rfl
theorem ztab17_21 (h s : ℝ) : Ztab097N 17 21 h s = 0 := rfl
theorem ztab17_22 (h s : ℝ) : Ztab097N 17 22 h s = 0 := rfl
theorem ztab17_23 (h s : ℝ) : Ztab097N 17 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row17 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 17 j = Ztab097 t 17 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv17, ztab17_0, ztab17_1, ztab17_2, ztab17_3, ztab17_4, ztab17_5, ztab17_6, ztab17_7, ztab17_8, ztab17_9, ztab17_10, ztab17_11, ztab17_12, ztab17_13, ztab17_14, ztab17_15, ztab17_16, ztab17_17, ztab17_18, ztab17_19, ztab17_20, ztab17_21, ztab17_22, ztab17_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv18 : ((18 : Fin 24) : ℕ) = 18 := rfl
theorem ztab18_0 (h s : ℝ) : Ztab097N 18 0 h s = 0 := rfl
theorem ztab18_1 (h s : ℝ) : Ztab097N 18 1 h s = 0 := rfl
theorem ztab18_2 (h s : ℝ) : Ztab097N 18 2 h s = 0 := rfl
theorem ztab18_3 (h s : ℝ) : Ztab097N 18 3 h s = 0 := rfl
theorem ztab18_4 (h s : ℝ) : Ztab097N 18 4 h s = 0 := rfl
theorem ztab18_5 (h s : ℝ) : Ztab097N 18 5 h s = 0 := rfl
theorem ztab18_6 (h s : ℝ) : Ztab097N 18 6 h s = 0 := rfl
theorem ztab18_7 (h s : ℝ) : Ztab097N 18 7 h s = 0 := rfl
theorem ztab18_8 (h s : ℝ) : Ztab097N 18 8 h s = 0 := rfl
theorem ztab18_9 (h s : ℝ) : Ztab097N 18 9 h s = 0 := rfl
theorem ztab18_10 (h s : ℝ) : Ztab097N 18 10 h s = 0 := rfl
theorem ztab18_11 (h s : ℝ) : Ztab097N 18 11 h s = 0 := rfl
theorem ztab18_12 (h s : ℝ) : Ztab097N 18 12 h s = 0 := rfl
theorem ztab18_13 (h s : ℝ) : Ztab097N 18 13 h s = 0 := rfl
theorem ztab18_14 (h s : ℝ) : Ztab097N 18 14 h s = 0 := rfl
theorem ztab18_15 (h s : ℝ) : Ztab097N 18 15 h s = (1 : ℝ) := rfl
theorem ztab18_16 (h s : ℝ) : Ztab097N 18 16 h s = 0 := rfl
theorem ztab18_17 (h s : ℝ) : Ztab097N 18 17 h s = 0 := rfl
theorem ztab18_18 (h s : ℝ) : Ztab097N 18 18 h s = 0 := rfl
theorem ztab18_19 (h s : ℝ) : Ztab097N 18 19 h s = 0 := rfl
theorem ztab18_20 (h s : ℝ) : Ztab097N 18 20 h s = 0 := rfl
theorem ztab18_21 (h s : ℝ) : Ztab097N 18 21 h s = h / s := rfl
theorem ztab18_22 (h s : ℝ) : Ztab097N 18 22 h s = 0 := rfl
theorem ztab18_23 (h s : ℝ) : Ztab097N 18 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row18 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 18 j = Ztab097 t 18 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv18, ztab18_0, ztab18_1, ztab18_2, ztab18_3, ztab18_4, ztab18_5, ztab18_6, ztab18_7, ztab18_8, ztab18_9, ztab18_10, ztab18_11, ztab18_12, ztab18_13, ztab18_14, ztab18_15, ztab18_16, ztab18_17, ztab18_18, ztab18_19, ztab18_20, ztab18_21, ztab18_22, ztab18_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv19 : ((19 : Fin 24) : ℕ) = 19 := rfl
theorem ztab19_0 (h s : ℝ) : Ztab097N 19 0 h s = 0 := rfl
theorem ztab19_1 (h s : ℝ) : Ztab097N 19 1 h s = 0 := rfl
theorem ztab19_2 (h s : ℝ) : Ztab097N 19 2 h s = 0 := rfl
theorem ztab19_3 (h s : ℝ) : Ztab097N 19 3 h s = 0 := rfl
theorem ztab19_4 (h s : ℝ) : Ztab097N 19 4 h s = 0 := rfl
theorem ztab19_5 (h s : ℝ) : Ztab097N 19 5 h s = 0 := rfl
theorem ztab19_6 (h s : ℝ) : Ztab097N 19 6 h s = 0 := rfl
theorem ztab19_7 (h s : ℝ) : Ztab097N 19 7 h s = 0 := rfl
theorem ztab19_8 (h s : ℝ) : Ztab097N 19 8 h s = 0 := rfl
theorem ztab19_9 (h s : ℝ) : Ztab097N 19 9 h s = 0 := rfl
theorem ztab19_10 (h s : ℝ) : Ztab097N 19 10 h s = 0 := rfl
theorem ztab19_11 (h s : ℝ) : Ztab097N 19 11 h s = 0 := rfl
theorem ztab19_12 (h s : ℝ) : Ztab097N 19 12 h s = 0 := rfl
theorem ztab19_13 (h s : ℝ) : Ztab097N 19 13 h s = 0 := rfl
theorem ztab19_14 (h s : ℝ) : Ztab097N 19 14 h s = 0 := rfl
theorem ztab19_15 (h s : ℝ) : Ztab097N 19 15 h s = 0 := rfl
theorem ztab19_16 (h s : ℝ) : Ztab097N 19 16 h s = (1 : ℝ) := rfl
theorem ztab19_17 (h s : ℝ) : Ztab097N 19 17 h s = 0 := rfl
theorem ztab19_18 (h s : ℝ) : Ztab097N 19 18 h s = 0 := rfl
theorem ztab19_19 (h s : ℝ) : Ztab097N 19 19 h s = 0 := rfl
theorem ztab19_20 (h s : ℝ) : Ztab097N 19 20 h s = 0 := rfl
theorem ztab19_21 (h s : ℝ) : Ztab097N 19 21 h s = 0 := rfl
theorem ztab19_22 (h s : ℝ) : Ztab097N 19 22 h s = h / s := rfl
theorem ztab19_23 (h s : ℝ) : Ztab097N 19 23 h s = 0 := rfl

theorem Z096_eq_Ztab097_row19 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 19 j = Ztab097 t 19 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv19, ztab19_0, ztab19_1, ztab19_2, ztab19_3, ztab19_4, ztab19_5, ztab19_6, ztab19_7, ztab19_8, ztab19_9, ztab19_10, ztab19_11, ztab19_12, ztab19_13, ztab19_14, ztab19_15, ztab19_16, ztab19_17, ztab19_18, ztab19_19, ztab19_20, ztab19_21, ztab19_22, ztab19_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

theorem fv20 : ((20 : Fin 24) : ℕ) = 20 := rfl
theorem ztab20_0 (h s : ℝ) : Ztab097N 20 0 h s = 0 := rfl
theorem ztab20_1 (h s : ℝ) : Ztab097N 20 1 h s = 0 := rfl
theorem ztab20_2 (h s : ℝ) : Ztab097N 20 2 h s = 0 := rfl
theorem ztab20_3 (h s : ℝ) : Ztab097N 20 3 h s = 0 := rfl
theorem ztab20_4 (h s : ℝ) : Ztab097N 20 4 h s = 0 := rfl
theorem ztab20_5 (h s : ℝ) : Ztab097N 20 5 h s = 0 := rfl
theorem ztab20_6 (h s : ℝ) : Ztab097N 20 6 h s = 0 := rfl
theorem ztab20_7 (h s : ℝ) : Ztab097N 20 7 h s = 0 := rfl
theorem ztab20_8 (h s : ℝ) : Ztab097N 20 8 h s = 0 := rfl
theorem ztab20_9 (h s : ℝ) : Ztab097N 20 9 h s = 0 := rfl
theorem ztab20_10 (h s : ℝ) : Ztab097N 20 10 h s = 0 := rfl
theorem ztab20_11 (h s : ℝ) : Ztab097N 20 11 h s = 0 := rfl
theorem ztab20_12 (h s : ℝ) : Ztab097N 20 12 h s = 0 := rfl
theorem ztab20_13 (h s : ℝ) : Ztab097N 20 13 h s = 0 := rfl
theorem ztab20_14 (h s : ℝ) : Ztab097N 20 14 h s = 0 := rfl
theorem ztab20_15 (h s : ℝ) : Ztab097N 20 15 h s = 0 := rfl
theorem ztab20_16 (h s : ℝ) : Ztab097N 20 16 h s = 0 := rfl
theorem ztab20_17 (h s : ℝ) : Ztab097N 20 17 h s = (1 : ℝ) := rfl
theorem ztab20_18 (h s : ℝ) : Ztab097N 20 18 h s = 0 := rfl
theorem ztab20_19 (h s : ℝ) : Ztab097N 20 19 h s = 0 := rfl
theorem ztab20_20 (h s : ℝ) : Ztab097N 20 20 h s = 0 := rfl
theorem ztab20_21 (h s : ℝ) : Ztab097N 20 21 h s = 0 := rfl
theorem ztab20_22 (h s : ℝ) : Ztab097N 20 22 h s = 0 := rfl
theorem ztab20_23 (h s : ℝ) : Ztab097N 20 23 h s = h / s := rfl

theorem Z096_eq_Ztab097_row20 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 20 j = Ztab097 t 20 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, fv20, ztab20_0, ztab20_1, ztab20_2, ztab20_3, ztab20_4, ztab20_5, ztab20_6, ztab20_7, ztab20_8, ztab20_9, ztab20_10, ztab20_11, ztab20_12, ztab20_13, ztab20_14, ztab20_15, ztab20_16, ztab20_17, ztab20_18, ztab20_19, ztab20_20, ztab20_21, ztab20_22, ztab20_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

end KWCoupF097
