import CPhysChecks
import Mathlib.Data.Matrix.Kronecker

set_option autoImplicit false
open scoped Matrix Kronecker
noncomputable section
namespace KWCPhysFrame007
open KWCPhys363

theorem j_entry0_0 : j 0 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry0_1 : j 0 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry0_2 : j 0 2 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry0_3 : j 0 3 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((1) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry0_4 : j 0 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (1) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((1) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry0_5 : j 0 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry0_6 : j 0 6 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry0_7 : j 0 7 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_0 : j 1 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (1) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((1) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_1 : j 1 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_2 : j 1 2 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (-1) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_3 : j 1 3 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_4 : j 1 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_5 : j 1 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (1) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_6 : j 1 6 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry1_7 : j 1 7 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((1) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (1) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_0 : j 2 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (1) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((-1) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_1 : j 2 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_2 : j 2 2 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (-1) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_3 : j 2 3 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_4 : j 2 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_5 : j 2 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (1) + (0)))))))))))))))) - ((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_6 : j 2 6 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry2_7 : j 2 7 = 1 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (-1) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((-1) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 1
  norm_num

theorem j_entry3_0 : j 3 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry3_1 : j 3 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry3_2 : j 3 2 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry3_3 : j 3 3 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry3_4 : j 3 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry3_5 : j 3 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry3_6 : j 3 6 = -1 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = -1
  norm_num

theorem j_entry3_7 : j 3 7 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_0 : j 4 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((-1) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (1) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_1 : j 4 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_2 : j 4 2 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (0)))))))))))))))) - ((0) * (-1) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_3 : j 4 3 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_4 : j 4 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_5 : j 4 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (1) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_6 : j 4 6 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry4_7 : j 4 7 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((-1) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (1) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_0 : j 5 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_1 : j 5 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_2 : j 5 2 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_3 : j 5 3 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (-1) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((-1) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_4 : j 5 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((1) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (-1) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_5 : j 5 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_6 : j 5 6 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (-1) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry5_7 : j 5 7 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((-1) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry6_0 : j 6 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry6_1 : j 6 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry6_2 : j 6 2 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry6_3 : j 6 3 = 1 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((-1) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (-1) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 1
  norm_num

theorem j_entry6_4 : j 6 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((-1) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (-1) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry6_5 : j 6 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry6_6 : j 6 6 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (-1) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry6_7 : j 6 7 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry7_0 : j 7 0 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (0)))))))))))))))) - ((-1) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry7_1 : j 7 1 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry7_2 : j 7 2 = -1 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((-1) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = -1
  norm_num

theorem j_entry7_3 : j 7 3 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry7_4 : j 7 4 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (-1) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry7_5 : j 7 5 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (0)))))))))))))))) - ((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry7_6 : j 7 6 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (-1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((-1) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_entry7_7 : j 7 7 = 0 := by
  simp only [j, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 / 2 : ℝ) * (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((1) * (0) + (((0) * (-1) + (((0) * (0) + (((0) * (0) + (0)))))))))))))))) - ((-1) * (0) + (((0) * (1) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (((0) * (0) + (0))))))))))))))))) = 0
  norm_num

theorem j_skew : j.transpose = -j := by
  ext i k
  fin_cases i <;> fin_cases k
  · change j 0 0 = -(j 0 0)
    rw [j_entry0_0] <;> norm_num
  · change j 1 0 = -(j 0 1)
    rw [j_entry1_0, j_entry0_1] <;> norm_num
  · change j 2 0 = -(j 0 2)
    rw [j_entry2_0, j_entry0_2] <;> norm_num
  · change j 3 0 = -(j 0 3)
    rw [j_entry3_0, j_entry0_3] <;> norm_num
  · change j 4 0 = -(j 0 4)
    rw [j_entry4_0, j_entry0_4] <;> norm_num
  · change j 5 0 = -(j 0 5)
    rw [j_entry5_0, j_entry0_5] <;> norm_num
  · change j 6 0 = -(j 0 6)
    rw [j_entry6_0, j_entry0_6] <;> norm_num
  · change j 7 0 = -(j 0 7)
    rw [j_entry7_0, j_entry0_7] <;> norm_num
  · change j 0 1 = -(j 1 0)
    rw [j_entry0_1, j_entry1_0] <;> norm_num
  · change j 1 1 = -(j 1 1)
    rw [j_entry1_1] <;> norm_num
  · change j 2 1 = -(j 1 2)
    rw [j_entry2_1, j_entry1_2] <;> norm_num
  · change j 3 1 = -(j 1 3)
    rw [j_entry3_1, j_entry1_3] <;> norm_num
  · change j 4 1 = -(j 1 4)
    rw [j_entry4_1, j_entry1_4] <;> norm_num
  · change j 5 1 = -(j 1 5)
    rw [j_entry5_1, j_entry1_5] <;> norm_num
  · change j 6 1 = -(j 1 6)
    rw [j_entry6_1, j_entry1_6] <;> norm_num
  · change j 7 1 = -(j 1 7)
    rw [j_entry7_1, j_entry1_7] <;> norm_num
  · change j 0 2 = -(j 2 0)
    rw [j_entry0_2, j_entry2_0] <;> norm_num
  · change j 1 2 = -(j 2 1)
    rw [j_entry1_2, j_entry2_1] <;> norm_num
  · change j 2 2 = -(j 2 2)
    rw [j_entry2_2] <;> norm_num
  · change j 3 2 = -(j 2 3)
    rw [j_entry3_2, j_entry2_3] <;> norm_num
  · change j 4 2 = -(j 2 4)
    rw [j_entry4_2, j_entry2_4] <;> norm_num
  · change j 5 2 = -(j 2 5)
    rw [j_entry5_2, j_entry2_5] <;> norm_num
  · change j 6 2 = -(j 2 6)
    rw [j_entry6_2, j_entry2_6] <;> norm_num
  · change j 7 2 = -(j 2 7)
    rw [j_entry7_2, j_entry2_7] <;> norm_num
  · change j 0 3 = -(j 3 0)
    rw [j_entry0_3, j_entry3_0] <;> norm_num
  · change j 1 3 = -(j 3 1)
    rw [j_entry1_3, j_entry3_1] <;> norm_num
  · change j 2 3 = -(j 3 2)
    rw [j_entry2_3, j_entry3_2] <;> norm_num
  · change j 3 3 = -(j 3 3)
    rw [j_entry3_3] <;> norm_num
  · change j 4 3 = -(j 3 4)
    rw [j_entry4_3, j_entry3_4] <;> norm_num
  · change j 5 3 = -(j 3 5)
    rw [j_entry5_3, j_entry3_5] <;> norm_num
  · change j 6 3 = -(j 3 6)
    rw [j_entry6_3, j_entry3_6] <;> norm_num
  · change j 7 3 = -(j 3 7)
    rw [j_entry7_3, j_entry3_7] <;> norm_num
  · change j 0 4 = -(j 4 0)
    rw [j_entry0_4, j_entry4_0] <;> norm_num
  · change j 1 4 = -(j 4 1)
    rw [j_entry1_4, j_entry4_1] <;> norm_num
  · change j 2 4 = -(j 4 2)
    rw [j_entry2_4, j_entry4_2] <;> norm_num
  · change j 3 4 = -(j 4 3)
    rw [j_entry3_4, j_entry4_3] <;> norm_num
  · change j 4 4 = -(j 4 4)
    rw [j_entry4_4] <;> norm_num
  · change j 5 4 = -(j 4 5)
    rw [j_entry5_4, j_entry4_5] <;> norm_num
  · change j 6 4 = -(j 4 6)
    rw [j_entry6_4, j_entry4_6] <;> norm_num
  · change j 7 4 = -(j 4 7)
    rw [j_entry7_4, j_entry4_7] <;> norm_num
  · change j 0 5 = -(j 5 0)
    rw [j_entry0_5, j_entry5_0] <;> norm_num
  · change j 1 5 = -(j 5 1)
    rw [j_entry1_5, j_entry5_1] <;> norm_num
  · change j 2 5 = -(j 5 2)
    rw [j_entry2_5, j_entry5_2] <;> norm_num
  · change j 3 5 = -(j 5 3)
    rw [j_entry3_5, j_entry5_3] <;> norm_num
  · change j 4 5 = -(j 5 4)
    rw [j_entry4_5, j_entry5_4] <;> norm_num
  · change j 5 5 = -(j 5 5)
    rw [j_entry5_5] <;> norm_num
  · change j 6 5 = -(j 5 6)
    rw [j_entry6_5, j_entry5_6] <;> norm_num
  · change j 7 5 = -(j 5 7)
    rw [j_entry7_5, j_entry5_7] <;> norm_num
  · change j 0 6 = -(j 6 0)
    rw [j_entry0_6, j_entry6_0] <;> norm_num
  · change j 1 6 = -(j 6 1)
    rw [j_entry1_6, j_entry6_1] <;> norm_num
  · change j 2 6 = -(j 6 2)
    rw [j_entry2_6, j_entry6_2] <;> norm_num
  · change j 3 6 = -(j 6 3)
    rw [j_entry3_6, j_entry6_3] <;> norm_num
  · change j 4 6 = -(j 6 4)
    rw [j_entry4_6, j_entry6_4] <;> norm_num
  · change j 5 6 = -(j 6 5)
    rw [j_entry5_6, j_entry6_5] <;> norm_num
  · change j 6 6 = -(j 6 6)
    rw [j_entry6_6] <;> norm_num
  · change j 7 6 = -(j 6 7)
    rw [j_entry7_6, j_entry6_7] <;> norm_num
  · change j 0 7 = -(j 7 0)
    rw [j_entry0_7, j_entry7_0] <;> norm_num
  · change j 1 7 = -(j 7 1)
    rw [j_entry1_7, j_entry7_1] <;> norm_num
  · change j 2 7 = -(j 7 2)
    rw [j_entry2_7, j_entry7_2] <;> norm_num
  · change j 3 7 = -(j 7 3)
    rw [j_entry3_7, j_entry7_3] <;> norm_num
  · change j 4 7 = -(j 7 4)
    rw [j_entry4_7, j_entry7_4] <;> norm_num
  · change j 5 7 = -(j 7 5)
    rw [j_entry5_7, j_entry7_5] <;> norm_num
  · change j 6 7 = -(j 7 6)
    rw [j_entry6_7, j_entry7_6] <;> norm_num
  · change j 7 7 = -(j 7 7)
    rw [j_entry7_7] <;> norm_num

theorem adT_skew : adT.transpose = -adT := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [adT, Matrix.transpose_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']

/-- The equivalence is only an index map; G and L remain the accepted literal matrices. -/
noncomputable def flatten : Fin 24 ≃ Fin 8 × Fin 3 :=
  (finProdFinEquiv (m := 8) (n := 3)).symm

theorem kr_submatrix (B : Mat8) (D : Mat3) :
    kr B D = (Matrix.kronecker B D).submatrix flatten flatten := rfl

theorem kr_mul (B E : Mat8) (D F : Mat3) :
    kr B D * kr E F = kr (B * E) (D * F) := by
  simp only [kr_submatrix]
  rw [Matrix.submatrix_mul_equiv _ _ flatten flatten flatten]
  exact congrArg (fun Q => Q.submatrix flatten flatten)
    (Matrix.mul_kronecker_mul B E D F).symm

theorem kr_transpose (B : Mat8) (D : Mat3) :
    (kr B D).transpose = kr B.transpose D.transpose := rfl

theorem kr_neg_left (B : Mat8) (D : Mat3) : kr (-B) D = -kr B D := by
  ext i k
  exact neg_mul _ _

theorem kr_neg_right (B : Mat8) (D : Mat3) : kr B (-D) = -kr B D := by
  ext i k
  exact mul_neg _ _

theorem frame_G_skew : G.transpose = -G := by
  rw [G, Matrix.transpose_add, kr_transpose, j_skew, Matrix.transpose_one,
    kr_neg_left]
  have hl : L.transpose = -L := by
    rw [L, kr_transpose, Matrix.transpose_one, adT_skew, kr_neg_right]
  rw [hl, neg_add]

theorem frame_L_skew : L.transpose = -L := by
  rw [L, kr_transpose, Matrix.transpose_one, adT_skew, kr_neg_right]

theorem frame_G_L_commute : G * L = L * G := by
  rw [G, add_mul, mul_add]
  congr 1
  rw [L, kr_mul, kr_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Exact frozen root, no matrix identities or analytic properties as premises. -/
theorem literal_frame_algebra :
    KWCPhys363.G.transpose = -KWCPhys363.G ∧
    KWCPhys363.L.transpose = -KWCPhys363.L ∧
    KWCPhys363.G * KWCPhys363.L = KWCPhys363.L * KWCPhys363.G :=
  ⟨frame_G_skew, frame_L_skew, frame_G_L_commute⟩

theorem G_skew : KWCPhys363.G.transpose = -KWCPhys363.G :=
  literal_frame_algebra.1
theorem L_skew : KWCPhys363.L.transpose = -KWCPhys363.L :=
  literal_frame_algebra.2.1
theorem G_L_commute : KWCPhys363.G * KWCPhys363.L =
    KWCPhys363.L * KWCPhys363.G := literal_frame_algebra.2.2

end KWCPhysFrame007
