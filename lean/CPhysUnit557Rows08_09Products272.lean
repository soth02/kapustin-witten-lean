import CPhysUnit557Rows08_09Correction272

import CPhysUnit557Rows08_09Lambda272

open KWCPhys363

open scoped Matrix BigOperators

namespace CPhysUnit557Rows08_09Clearing272

theorem correction_products_8 (h : ℝ) (j : Fin (24+24)) :
    (Λ * Corr h) 8 j = 0 ∧ (Corr h * Λ) 8 j = 0 ∧ (Corr h * Corr h) 8 j = 0 := by
  constructor
  · simp only [Matrix.mul_apply, lambda_row_8]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Corr_row_8, Corr_row_22, Corr_row_31, Corr_row_47, mul_zero, add_zero]
  · constructor <;> simp only [Matrix.mul_apply, Corr_row_8, zero_mul, Finset.sum_const_zero]

theorem correction_products_32 (h : ℝ) (j : Fin (24+24)) :
    (Λ * Corr h) 32 j = 0 ∧ (Corr h * Λ) 32 j = 0 ∧ (Corr h * Corr h) 32 j = 0 := by
  constructor
  · simp only [Matrix.mul_apply, lambda_row_32]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Corr_row_7, Corr_row_23, Corr_row_32, Corr_row_46, mul_zero, add_zero]
  · constructor <;> simp only [Matrix.mul_apply, Corr_row_32, zero_mul, Finset.sum_const_zero]

end CPhysUnit557Rows08_09Clearing272
