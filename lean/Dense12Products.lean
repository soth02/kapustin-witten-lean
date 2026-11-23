import Dense12Factors
import Dense12Mode
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense12
theorem sum_A48_12 (z : ℝ) (F : Fin 48 → ℝ) :
    (∑ m : Fin 48, A48 z 12 m * F m) = (-pA c2 z) * F 2 + (pA c2 z) * F 4 + (pA c4 z) * F 11 + (pA c5 z) * F 12 + (pA c4 z) * F 19 + (pA c2 z) * F 25 + (pA c2 z) * F 29 + (-pA c4 z) * F 34 + (pA c5 z) * F 39 + (pA c4 z) * F 44 := by
  simp only [A48_row_12, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem AA_row_12 (z : ℝ) (j : Fin 48) :
    (A48 z * A48 z) 12 j = (-pA c2 z) * (A48 z) 2 j + (pA c2 z) * (A48 z) 4 j + (pA c4 z) * (A48 z) 11 j + (pA c5 z) * (A48 z) 12 j + (pA c4 z) * (A48 z) 19 j + (pA c2 z) * (A48 z) 25 j + (pA c2 z) * (A48 z) 29 j + (-pA c4 z) * (A48 z) 34 j + (pA c5 z) * (A48 z) 39 j + (pA c4 z) * (A48 z) 44 j := by
  rw [Matrix.mul_apply, sum_A48_12]
theorem AL_row_12 (z : ℝ) (j : Fin 48) :
    (A48 z * Λ) 12 j = (-pA c2 z) * Λ 2 j + (pA c2 z) * Λ 4 j + (pA c4 z) * Λ 11 j + (pA c5 z) * Λ 12 j + (pA c4 z) * Λ 19 j + (pA c2 z) * Λ 25 j + (pA c2 z) * Λ 29 j + (-pA c4 z) * Λ 34 j + (pA c5 z) * Λ 39 j + (pA c4 z) * Λ 44 j := by
  rw [Matrix.mul_apply, sum_A48_12]
theorem LA_row_12 (z : ℝ) (j : Fin 48) :
    (Λ * A48 z) 12 j = A48 z 12 j := by
  simp [Matrix.mul_apply, Lambda_row_12]
theorem sum_A48_36 (z : ℝ) (F : Fin 48 → ℝ) :
    (∑ m : Fin 48, A48 z 36 m * F m) = (-pA c2 z) * F 1 + (-pA c2 z) * F 5 + (pA c4 z) * F 10 + (-pA c5 z) * F 15 + (-pA c4 z) * F 20 + (-pA c2 z) * F 26 + (pA c2 z) * F 28 + (pA c4 z) * F 35 + (pA c5 z) * F 36 + (pA c4 z) * F 43 := by
  simp only [A48_row_36, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem AA_row_36 (z : ℝ) (j : Fin 48) :
    (A48 z * A48 z) 36 j = (-pA c2 z) * (A48 z) 1 j + (-pA c2 z) * (A48 z) 5 j + (pA c4 z) * (A48 z) 10 j + (-pA c5 z) * (A48 z) 15 j + (-pA c4 z) * (A48 z) 20 j + (-pA c2 z) * (A48 z) 26 j + (pA c2 z) * (A48 z) 28 j + (pA c4 z) * (A48 z) 35 j + (pA c5 z) * (A48 z) 36 j + (pA c4 z) * (A48 z) 43 j := by
  rw [Matrix.mul_apply, sum_A48_36]
theorem AL_row_36 (z : ℝ) (j : Fin 48) :
    (A48 z * Λ) 36 j = (-pA c2 z) * Λ 1 j + (-pA c2 z) * Λ 5 j + (pA c4 z) * Λ 10 j + (-pA c5 z) * Λ 15 j + (-pA c4 z) * Λ 20 j + (-pA c2 z) * Λ 26 j + (pA c2 z) * Λ 28 j + (pA c4 z) * Λ 35 j + (pA c5 z) * Λ 36 j + (pA c4 z) * Λ 43 j := by
  rw [Matrix.mul_apply, sum_A48_36]
theorem LA_row_36 (z : ℝ) (j : Fin 48) :
    (Λ * A48 z) 36 j = A48 z 36 j := by
  simp [Matrix.mul_apply, Lambda_row_36]

end Dense12
