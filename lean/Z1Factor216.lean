import Z1Jn216
import Z1Gram216
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace Z1R03216
noncomputable def z1cof (h r : ℝ) : Mat24 := fun u v =>
      match u.val, v.val with
      | 3, 3 => -2 * r ^ 4 - 2 * h ^ 2 * r ^ 2 + 2 * h ^ 4 * r ^ 2
      | 3, 8 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 3, 13 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 3, 17 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 3, 22 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 4, 2 => -r ^ 2 + 2 * h ^ 2 * r ^ 2 - h ^ 4 * r ^ 2
      | 4, 4 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 4, 11 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 4, 12 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 4, 21 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 5, 1 => r ^ 2 - 2 * h ^ 2 * r ^ 2 + h ^ 4 * r ^ 2
      | 5, 5 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 5, 6 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 5, 10 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 5, 15 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | _, _ => 0
theorem z1_dd_row_3 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 3 j = z1tab_dd h r 3 j := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, z1_gram_row_3, z1_gram_row_4, z1_gram_row_5, z1_jj_row_3, z1_jj_row_4, z1_jj_row_5, z1_hsq_row_3, z1_hsq_row_4, z1_hsq_row_5, z1_nn_row_3, z1_nn_row_4, z1_nn_row_5]
  fin_cases j <;> norm_num [z1tab_dd, z1tab_dd_row3, z1tab_dd_row4, z1tab_dd_row5, z1tab_gram, z1tab_gram_row3, z1tab_gram_row4, z1tab_gram_row5, z1tab_jj, z1tab_jj_row3, z1tab_jj_row4, z1tab_jj_row5, z1tab_hsq, z1tab_hsq_row3, z1tab_hsq_row4, z1tab_hsq_row5, z1tab_nn, z1tab_nn_row3, z1tab_nn_row4, z1tab_nn_row5, ZPN209.bs, ZPN209.cs, ZPN209.qb, p, q, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem z1_dd_row_4 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 4 j = z1tab_dd h r 4 j := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, z1_gram_row_3, z1_gram_row_4, z1_gram_row_5, z1_jj_row_3, z1_jj_row_4, z1_jj_row_5, z1_hsq_row_3, z1_hsq_row_4, z1_hsq_row_5, z1_nn_row_3, z1_nn_row_4, z1_nn_row_5]
  fin_cases j <;> norm_num [z1tab_dd, z1tab_dd_row3, z1tab_dd_row4, z1tab_dd_row5, z1tab_gram, z1tab_gram_row3, z1tab_gram_row4, z1tab_gram_row5, z1tab_jj, z1tab_jj_row3, z1tab_jj_row4, z1tab_jj_row5, z1tab_hsq, z1tab_hsq_row3, z1tab_hsq_row4, z1tab_hsq_row5, z1tab_nn, z1tab_nn_row3, z1tab_nn_row4, z1tab_nn_row5, ZPN209.bs, ZPN209.cs, ZPN209.qb, p, q, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem z1_dd_row_5 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 5 j = z1tab_dd h r 5 j := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, z1_gram_row_3, z1_gram_row_4, z1_gram_row_5, z1_jj_row_3, z1_jj_row_4, z1_jj_row_5, z1_hsq_row_3, z1_hsq_row_4, z1_hsq_row_5, z1_nn_row_3, z1_nn_row_4, z1_nn_row_5]
  fin_cases j <;> norm_num [z1tab_dd, z1tab_dd_row3, z1tab_dd_row4, z1tab_dd_row5, z1tab_gram, z1tab_gram_row3, z1tab_gram_row4, z1tab_gram_row5, z1tab_jj, z1tab_jj_row3, z1tab_jj_row4, z1tab_jj_row5, z1tab_hsq, z1tab_hsq_row3, z1tab_hsq_row4, z1tab_hsq_row5, z1tab_nn, z1tab_nn_row3, z1tab_nn_row4, z1tab_nn_row5, ZPN209.bs, ZPN209.cs, ZPN209.qb, p, q, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem z1_factor_row_3 (h r : ℝ) (j : Fin 24) :
    ZPN209.dd h r 3 j = (r^2+h^2-1) * z1cof h r 3 j := by
  rw [z1_dd_row_3]
  fin_cases j <;> norm_num [z1tab_dd, z1tab_dd_row3, z1cof] <;> ring
theorem z1_factor_row_4 (h r : ℝ) (j : Fin 24) :
    ZPN209.dd h r 4 j = (r^2+h^2-1) * z1cof h r 4 j := by
  rw [z1_dd_row_4]
  fin_cases j <;> norm_num [z1tab_dd, z1tab_dd_row4, z1cof] <;> ring
theorem z1_factor_row_5 (h r : ℝ) (j : Fin 24) :
    ZPN209.dd h r 5 j = (r^2+h^2-1) * z1cof h r 5 j := by
  rw [z1_dd_row_5]
  fin_cases j <;> norm_num [z1tab_dd, z1tab_dd_row5, z1cof] <;> ring
end Z1R03216
