import SourceCheck096
/-
Packet 097, lane B -- ACTUAL coupling correspondence, row 0 of the Z identity,
UNIVERSAL in the second index.  Each frozen table value is reached by a `rfl` row
lemma, never by simp-unfolding the generated matcher (packets 055-060).
-/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWCoup097

open KWPhysK2096 KWSparse097

/-! ### Literal `rfl` row lemmas for row 0 of the frozen Z table -/

theorem ztab0_0 (h s : ℝ) : Ztab097N 0 0 h s = 0 := rfl
theorem ztab0_1 (h s : ℝ) : Ztab097N 0 1 h s = 0 := rfl
theorem ztab0_2 (h s : ℝ) : Ztab097N 0 2 h s = 0 := rfl
theorem ztab0_3 (h s : ℝ) : Ztab097N 0 3 h s = 0 := rfl
theorem ztab0_4 (h s : ℝ) : Ztab097N 0 4 h s = 0 := rfl
theorem ztab0_5 (h s : ℝ) : Ztab097N 0 5 h s = 0 := rfl
theorem ztab0_6 (h s : ℝ) : Ztab097N 0 6 h s = 0 := rfl
theorem ztab0_7 (h s : ℝ) : Ztab097N 0 7 h s = 0 := rfl
theorem ztab0_8 (h s : ℝ) : Ztab097N 0 8 h s = 0 := rfl
theorem ztab0_9 (h s : ℝ) : Ztab097N 0 9 h s = 0 := rfl
theorem ztab0_10 (h s : ℝ) : Ztab097N 0 10 h s = 0 := rfl
theorem ztab0_11 (h s : ℝ) : Ztab097N 0 11 h s = 0 := rfl
theorem ztab0_12 (h s : ℝ) : Ztab097N 0 12 h s = 0 := rfl
theorem ztab0_13 (h s : ℝ) : Ztab097N 0 13 h s = 0 := rfl
theorem ztab0_14 (h s : ℝ) : Ztab097N 0 14 h s = 0 := rfl
theorem ztab0_15 (h s : ℝ) : Ztab097N 0 15 h s = -h / s := rfl
theorem ztab0_16 (h s : ℝ) : Ztab097N 0 16 h s = 0 := rfl
theorem ztab0_17 (h s : ℝ) : Ztab097N 0 17 h s = 0 := rfl
theorem ztab0_18 (h s : ℝ) : Ztab097N 0 18 h s = 0 := rfl
theorem ztab0_19 (h s : ℝ) : Ztab097N 0 19 h s = 0 := rfl
theorem ztab0_20 (h s : ℝ) : Ztab097N 0 20 h s = 0 := rfl
theorem ztab0_21 (h s : ℝ) : Ztab097N 0 21 h s = (1 : ℝ) := rfl
theorem ztab0_22 (h s : ℝ) : Ztab097N 0 22 h s = 0 := rfl
theorem ztab0_23 (h s : ℝ) : Ztab097N 0 23 h s = 0 := rfl

/-- **Lane B, row 0 of the actual Z correspondence, universal in `j`.** -/
theorem Z096_eq_Ztab097_row0 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (j : Fin 24) :
    Z096 t 0 j = Ztab097 t 0 j := by
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [Ztab097_def]
  fin_cases j <;>
    simp only [Fin.val_mk, ztab0_0, ztab0_1, ztab0_2, ztab0_3, ztab0_4, ztab0_5, ztab0_6, ztab0_7, ztab0_8, ztab0_9, ztab0_10, ztab0_11, ztab0_12, ztab0_13, ztab0_14, ztab0_15, ztab0_16, ztab0_17, ztab0_18, ztab0_19, ztab0_20, ztab0_21, ztab0_22, ztab0_23] <;>
    simp only [Z096, matG096, matC096, sq096] <;>
    simp [KWSrcCheck096.src_Gamma055_0, KWSrcCheck096.src_Gamma055_1, KWSrcCheck096.src_Gamma055_2, KWSrcCheck096.src_Gamma055_3, KWSrcCheck096.src_Gamma055_4, KWSrcCheck096.src_Gamma055_5, KWSrcCheck096.src_Gamma055_6, KWSrcCheck096.src_Gamma055_7, KWSrcCheck096.src_Gamma055_8, KWSrcCheck096.src_Gamma055_9, KWSrcCheck096.src_Gamma055_10, KWSrcCheck096.src_Gamma055_11, KWSrcCheck096.src_Gamma055_12, KWSrcCheck096.src_Gamma055_13, KWSrcCheck096.src_Gamma055_14, KWSrcCheck096.src_Gamma055_15, KWSrcCheck096.src_Gamma055_16, KWSrcCheck096.src_Gamma055_17, KWSrcCheck096.src_Gamma055_18, KWSrcCheck096.src_Gamma055_19, KWSrcCheck096.src_Gamma055_20, KWSrcCheck096.src_Gamma055_21, KWSrcCheck096.src_Gamma055_22, KWSrcCheck096.src_Gamma055_23, KWSrcCheck096.src_Cphi055_0, KWSrcCheck096.src_Cphi055_1, KWSrcCheck096.src_Cphi055_2, KWSrcCheck096.src_Cphi055_3, KWSrcCheck096.src_Cphi055_4, KWSrcCheck096.src_Cphi055_5, KWSrcCheck096.src_Cphi055_6, KWSrcCheck096.src_Cphi055_7, KWSrcCheck096.src_Cphi055_8, KWSrcCheck096.src_Cphi055_9, KWSrcCheck096.src_Cphi055_10, KWSrcCheck096.src_Cphi055_11, KWSrcCheck096.src_Cphi055_12, KWSrcCheck096.src_Cphi055_13, KWSrcCheck096.src_Cphi055_14, KWSrcCheck096.src_Cphi055_15, KWSrcCheck096.src_Cphi055_16, KWSrcCheck096.src_Cphi055_17, KWSrcCheck096.src_Cphi055_18, KWSrcCheck096.src_Cphi055_19, KWSrcCheck096.src_Cphi055_20, KWSrcCheck096.src_Cphi055_21, KWSrcCheck096.src_Cphi055_22, KWSrcCheck096.src_Cphi055_23, Fin.sum_univ_succ, Pi.single_apply, ztab0_0, ztab0_1, ztab0_2, ztab0_3, ztab0_4, ztab0_5, ztab0_6, ztab0_7, ztab0_8, ztab0_9, ztab0_10, ztab0_11, ztab0_12, ztab0_13, ztab0_14, ztab0_15, ztab0_16, ztab0_17, ztab0_18, ztab0_19, ztab0_20, ztab0_21, ztab0_22, ztab0_23] <;>
    (try field_simp) <;> (try ring) <;> (try rfl)

end KWCoup097
