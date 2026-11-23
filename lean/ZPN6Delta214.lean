import ZPN6Base214
import ZPN6Gram18_214
import ZPN6Gram19_214
import ZPN6Gram20_214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace CPhysZeroCartesianPolynomialRows18To20214
noncomputable def cof6 (h r : ℝ) : Mat24 := fun u v =>
      match u.val, v.val with
      | 18, 8 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | 18, 13 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 18, 17 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 18, 18 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 + (2 / 3 : ℝ) * h ^ 4 + 2 * h ^ 4 * r ^ 2 + (1 / 9 : ℝ) * h ^ 6
      | 18, 22 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 19, 2 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 19, 11 => -r ^ 2 - 2 * r ^ 4 - 2 * h ^ 2 + 4 * h ^ 4 + h ^ 4 * r ^ 2 + (14 / 9 : ℝ) * h ^ 6
      | 19, 12 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 19, 19 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | 19, 21 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | 20, 1 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 20, 6 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 20, 10 => r ^ 2 + 2 * r ^ 4 + 2 * h ^ 2 - 4 * h ^ 4 - h ^ 4 * r ^ 2 - (14 / 9 : ℝ) * h ^ 6
      | 20, 15 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 20, 20 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | _, _ => 0
theorem e_dd_18_0 (h r : ℝ) : ZPN209.dd h r 18 0 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_0, e_jj_18_0, e_hsq_18_0, e_nn_18_0]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_1 (h r : ℝ) : ZPN209.dd h r 18 1 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_1, e_jj_18_1, e_hsq_18_1, e_nn_18_1]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_2 (h r : ℝ) : ZPN209.dd h r 18 2 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_2, e_jj_18_2, e_hsq_18_2, e_nn_18_2]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_3 (h r : ℝ) : ZPN209.dd h r 18 3 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_3, e_jj_18_3, e_hsq_18_3, e_nn_18_3]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_4 (h r : ℝ) : ZPN209.dd h r 18 4 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_4, e_jj_18_4, e_hsq_18_4, e_nn_18_4]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_5 (h r : ℝ) : ZPN209.dd h r 18 5 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_5, e_jj_18_5, e_hsq_18_5, e_nn_18_5]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_6 (h r : ℝ) : ZPN209.dd h r 18 6 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_6, e_jj_18_6, e_hsq_18_6, e_nn_18_6]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_7 (h r : ℝ) : ZPN209.dd h r 18 7 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_7, e_jj_18_7, e_hsq_18_7, e_nn_18_7]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_8 (h r : ℝ) : ZPN209.dd h r 18 8 = (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (3/1:ℝ)*h^5*r + (-7/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_8, e_jj_18_8, e_hsq_18_8, e_nn_18_8]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_9 (h r : ℝ) : ZPN209.dd h r 18 9 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_9, e_jj_18_9, e_hsq_18_9, e_nn_18_9]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_10 (h r : ℝ) : ZPN209.dd h r 18 10 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_10, e_jj_18_10, e_hsq_18_10, e_nn_18_10]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_11 (h r : ℝ) : ZPN209.dd h r 18 11 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_11, e_jj_18_11, e_hsq_18_11, e_nn_18_11]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_12 (h r : ℝ) : ZPN209.dd h r 18 12 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_12, e_jj_18_12, e_hsq_18_12, e_nn_18_12]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_13 (h r : ℝ) : ZPN209.dd h r 18 13 = (1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (3/1:ℝ)*h^2*r^2 + (-6/1:ℝ)*h^2*r^4 + (-1/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_13, e_jj_18_13, e_hsq_18_13, e_nn_18_13]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_14 (h r : ℝ) : ZPN209.dd h r 18 14 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_14, e_jj_18_14, e_hsq_18_14, e_nn_18_14]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_15 (h r : ℝ) : ZPN209.dd h r 18 15 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_15, e_jj_18_15, e_hsq_18_15, e_nn_18_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_16 (h r : ℝ) : ZPN209.dd h r 18 16 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_16, e_jj_18_16, e_hsq_18_16, e_nn_18_16]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_17 (h r : ℝ) : ZPN209.dd h r 18 17 = (1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (3/1:ℝ)*h^2*r^2 + (-6/1:ℝ)*h^2*r^4 + (-1/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_17, e_jj_18_17, e_hsq_18_17, e_nn_18_17]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_18 (h r : ℝ) : ZPN209.dd h r 18 18 = (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (1/3:ℝ)*h^4 + (-10/3:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (5/9:ℝ)*h^6 + (19/9:ℝ)*h^6*r^2 + (1/9:ℝ)*h^8 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_18, e_jj_18_18, e_hsq_18_18, e_nn_18_18]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_19 (h r : ℝ) : ZPN209.dd h r 18 19 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_19, e_jj_18_19, e_hsq_18_19, e_nn_18_19]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_20 (h r : ℝ) : ZPN209.dd h r 18 20 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_20, e_jj_18_20, e_hsq_18_20, e_nn_18_20]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_21 (h r : ℝ) : ZPN209.dd h r 18 21 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_21, e_jj_18_21, e_hsq_18_21, e_nn_18_21]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_22 (h r : ℝ) : ZPN209.dd h r 18 22 = (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (-3/1:ℝ)*h^5*r + (7/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_22, e_jj_18_22, e_hsq_18_22, e_nn_18_22]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_18_23 (h r : ℝ) : ZPN209.dd h r 18 23 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_18_23, e_jj_18_23, e_hsq_18_23, e_nn_18_23]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_0 (h r : ℝ) : ZPN209.dd h r 19 0 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_0, e_jj_19_0, e_hsq_19_0, e_nn_19_0]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_1 (h r : ℝ) : ZPN209.dd h r 19 1 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_1, e_jj_19_1, e_hsq_19_1, e_nn_19_1]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_2 (h r : ℝ) : ZPN209.dd h r 19 2 = (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (7/3:ℝ)*h^3*r + (-10/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-1/1:ℝ)*h^7*r := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_2, e_jj_19_2, e_hsq_19_2, e_nn_19_2]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_3 (h r : ℝ) : ZPN209.dd h r 19 3 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_3, e_jj_19_3, e_hsq_19_3, e_nn_19_3]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_4 (h r : ℝ) : ZPN209.dd h r 19 4 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_4, e_jj_19_4, e_hsq_19_4, e_nn_19_4]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_5 (h r : ℝ) : ZPN209.dd h r 19 5 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_5, e_jj_19_5, e_hsq_19_5, e_nn_19_5]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_6 (h r : ℝ) : ZPN209.dd h r 19 6 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_6, e_jj_19_6, e_hsq_19_6, e_nn_19_6]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_7 (h r : ℝ) : ZPN209.dd h r 19 7 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_7, e_jj_19_7, e_hsq_19_7, e_nn_19_7]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_8 (h r : ℝ) : ZPN209.dd h r 19 8 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_8, e_jj_19_8, e_hsq_19_8, e_nn_19_8]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_9 (h r : ℝ) : ZPN209.dd h r 19 9 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_9, e_jj_19_9, e_hsq_19_9, e_nn_19_9]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_10 (h r : ℝ) : ZPN209.dd h r 19 10 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_10, e_jj_19_10, e_hsq_19_10, e_nn_19_10]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_11 (h r : ℝ) : ZPN209.dd h r 19 11 = (1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (2/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-6/1:ℝ)*h^4 + (3/1:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (22/9:ℝ)*h^6 + (23/9:ℝ)*h^6*r^2 + (14/9:ℝ)*h^8 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_11, e_jj_19_11, e_hsq_19_11, e_nn_19_11]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_12 (h r : ℝ) : ZPN209.dd h r 19 12 = (-1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (2/1:ℝ)*r^6 + (-3/1:ℝ)*h^2*r^2 + (6/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_12, e_jj_19_12, e_hsq_19_12, e_nn_19_12]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_13 (h r : ℝ) : ZPN209.dd h r 19 13 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_13, e_jj_19_13, e_hsq_19_13, e_nn_19_13]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_14 (h r : ℝ) : ZPN209.dd h r 19 14 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_14, e_jj_19_14, e_hsq_19_14, e_nn_19_14]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_15 (h r : ℝ) : ZPN209.dd h r 19 15 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_15, e_jj_19_15, e_hsq_19_15, e_nn_19_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_16 (h r : ℝ) : ZPN209.dd h r 19 16 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_16, e_jj_19_16, e_hsq_19_16, e_nn_19_16]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_17 (h r : ℝ) : ZPN209.dd h r 19 17 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_17, e_jj_19_17, e_hsq_19_17, e_nn_19_17]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_18 (h r : ℝ) : ZPN209.dd h r 19 18 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_18, e_jj_19_18, e_hsq_19_18, e_nn_19_18]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_19 (h r : ℝ) : ZPN209.dd h r 19 19 = (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-2/1:ℝ)*h^2 + (4/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (6/1:ℝ)*h^4 + (-16/1:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-86/9:ℝ)*h^6 + (140/9:ℝ)*h^6*r^2 + (50/9:ℝ)*h^8 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_19, e_jj_19_19, e_hsq_19_19, e_nn_19_19]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_20 (h r : ℝ) : ZPN209.dd h r 19 20 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_20, e_jj_19_20, e_hsq_19_20, e_nn_19_20]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_21 (h r : ℝ) : ZPN209.dd h r 19 21 = (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (3/1:ℝ)*h^5*r + (-7/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_21, e_jj_19_21, e_hsq_19_21, e_nn_19_21]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_22 (h r : ℝ) : ZPN209.dd h r 19 22 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_22, e_jj_19_22, e_hsq_19_22, e_nn_19_22]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_19_23 (h r : ℝ) : ZPN209.dd h r 19 23 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_19_23, e_jj_19_23, e_hsq_19_23, e_nn_19_23]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_0 (h r : ℝ) : ZPN209.dd h r 20 0 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_0, e_jj_20_0, e_hsq_20_0, e_nn_20_0]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_1 (h r : ℝ) : ZPN209.dd h r 20 1 = (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-7/3:ℝ)*h^3*r + (10/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (1/1:ℝ)*h^7*r := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_1, e_jj_20_1, e_hsq_20_1, e_nn_20_1]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_2 (h r : ℝ) : ZPN209.dd h r 20 2 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_2, e_jj_20_2, e_hsq_20_2, e_nn_20_2]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_3 (h r : ℝ) : ZPN209.dd h r 20 3 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_3, e_jj_20_3, e_hsq_20_3, e_nn_20_3]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_4 (h r : ℝ) : ZPN209.dd h r 20 4 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_4, e_jj_20_4, e_hsq_20_4, e_nn_20_4]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_5 (h r : ℝ) : ZPN209.dd h r 20 5 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_5, e_jj_20_5, e_hsq_20_5, e_nn_20_5]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_6 (h r : ℝ) : ZPN209.dd h r 20 6 = (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (-3/1:ℝ)*h^5*r + (7/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_6, e_jj_20_6, e_hsq_20_6, e_nn_20_6]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_7 (h r : ℝ) : ZPN209.dd h r 20 7 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_7, e_jj_20_7, e_hsq_20_7, e_nn_20_7]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_8 (h r : ℝ) : ZPN209.dd h r 20 8 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_8, e_jj_20_8, e_hsq_20_8, e_nn_20_8]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_9 (h r : ℝ) : ZPN209.dd h r 20 9 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_9, e_jj_20_9, e_hsq_20_9, e_nn_20_9]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_10 (h r : ℝ) : ZPN209.dd h r 20 10 = (-1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (2/1:ℝ)*r^6 + (-2/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (6/1:ℝ)*h^4 + (-3/1:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-22/9:ℝ)*h^6 + (-23/9:ℝ)*h^6*r^2 + (-14/9:ℝ)*h^8 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_10, e_jj_20_10, e_hsq_20_10, e_nn_20_10]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_11 (h r : ℝ) : ZPN209.dd h r 20 11 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_11, e_jj_20_11, e_hsq_20_11, e_nn_20_11]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_12 (h r : ℝ) : ZPN209.dd h r 20 12 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_12, e_jj_20_12, e_hsq_20_12, e_nn_20_12]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_13 (h r : ℝ) : ZPN209.dd h r 20 13 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_13, e_jj_20_13, e_hsq_20_13, e_nn_20_13]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_14 (h r : ℝ) : ZPN209.dd h r 20 14 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_14, e_jj_20_14, e_hsq_20_14, e_nn_20_14]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_15 (h r : ℝ) : ZPN209.dd h r 20 15 = (-1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (2/1:ℝ)*r^6 + (-3/1:ℝ)*h^2*r^2 + (6/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_15, e_jj_20_15, e_hsq_20_15, e_nn_20_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_16 (h r : ℝ) : ZPN209.dd h r 20 16 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_16, e_jj_20_16, e_hsq_20_16, e_nn_20_16]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_17 (h r : ℝ) : ZPN209.dd h r 20 17 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_17, e_jj_20_17, e_hsq_20_17, e_nn_20_17]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_18 (h r : ℝ) : ZPN209.dd h r 20 18 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_18, e_jj_20_18, e_hsq_20_18, e_nn_20_18]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_19 (h r : ℝ) : ZPN209.dd h r 20 19 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_19, e_jj_20_19, e_hsq_20_19, e_nn_20_19]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_20 (h r : ℝ) : ZPN209.dd h r 20 20 = (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-2/1:ℝ)*h^2 + (4/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (6/1:ℝ)*h^4 + (-16/1:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-86/9:ℝ)*h^6 + (140/9:ℝ)*h^6*r^2 + (50/9:ℝ)*h^8 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_20, e_jj_20_20, e_hsq_20_20, e_nn_20_20]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_21 (h r : ℝ) : ZPN209.dd h r 20 21 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_21, e_jj_20_21, e_hsq_20_21, e_nn_20_21]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_22 (h r : ℝ) : ZPN209.dd h r 20 22 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_22, e_jj_20_22, e_hsq_20_22, e_nn_20_22]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem e_dd_20_23 (h r : ℝ) : ZPN209.dd h r 20 23 = 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e_gram_20_23, e_jj_20_23, e_hsq_20_23, e_nn_20_23]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb] <;> ring
theorem fac_18_0 (h r : ℝ) : ZPN209.dd h r 18 0 = (r^2+h^2-1) * cof6 h r 18 0 := by
  rw [e_dd_18_0]
  norm_num [cof6] <;> ring
theorem fac_18_1 (h r : ℝ) : ZPN209.dd h r 18 1 = (r^2+h^2-1) * cof6 h r 18 1 := by
  rw [e_dd_18_1]
  norm_num [cof6] <;> ring
theorem fac_18_2 (h r : ℝ) : ZPN209.dd h r 18 2 = (r^2+h^2-1) * cof6 h r 18 2 := by
  rw [e_dd_18_2]
  norm_num [cof6] <;> ring
theorem fac_18_3 (h r : ℝ) : ZPN209.dd h r 18 3 = (r^2+h^2-1) * cof6 h r 18 3 := by
  rw [e_dd_18_3]
  norm_num [cof6] <;> ring
theorem fac_18_4 (h r : ℝ) : ZPN209.dd h r 18 4 = (r^2+h^2-1) * cof6 h r 18 4 := by
  rw [e_dd_18_4]
  norm_num [cof6] <;> ring
theorem fac_18_5 (h r : ℝ) : ZPN209.dd h r 18 5 = (r^2+h^2-1) * cof6 h r 18 5 := by
  rw [e_dd_18_5]
  norm_num [cof6] <;> ring
theorem fac_18_6 (h r : ℝ) : ZPN209.dd h r 18 6 = (r^2+h^2-1) * cof6 h r 18 6 := by
  rw [e_dd_18_6]
  norm_num [cof6] <;> ring
theorem fac_18_7 (h r : ℝ) : ZPN209.dd h r 18 7 = (r^2+h^2-1) * cof6 h r 18 7 := by
  rw [e_dd_18_7]
  norm_num [cof6] <;> ring
theorem fac_18_8 (h r : ℝ) : ZPN209.dd h r 18 8 = (r^2+h^2-1) * cof6 h r 18 8 := by
  rw [e_dd_18_8]
  norm_num [cof6] <;> ring
theorem fac_18_9 (h r : ℝ) : ZPN209.dd h r 18 9 = (r^2+h^2-1) * cof6 h r 18 9 := by
  rw [e_dd_18_9]
  norm_num [cof6] <;> ring
theorem fac_18_10 (h r : ℝ) : ZPN209.dd h r 18 10 = (r^2+h^2-1) * cof6 h r 18 10 := by
  rw [e_dd_18_10]
  norm_num [cof6] <;> ring
theorem fac_18_11 (h r : ℝ) : ZPN209.dd h r 18 11 = (r^2+h^2-1) * cof6 h r 18 11 := by
  rw [e_dd_18_11]
  norm_num [cof6] <;> ring
theorem fac_18_12 (h r : ℝ) : ZPN209.dd h r 18 12 = (r^2+h^2-1) * cof6 h r 18 12 := by
  rw [e_dd_18_12]
  norm_num [cof6] <;> ring
theorem fac_18_13 (h r : ℝ) : ZPN209.dd h r 18 13 = (r^2+h^2-1) * cof6 h r 18 13 := by
  rw [e_dd_18_13]
  norm_num [cof6] <;> ring
theorem fac_18_14 (h r : ℝ) : ZPN209.dd h r 18 14 = (r^2+h^2-1) * cof6 h r 18 14 := by
  rw [e_dd_18_14]
  norm_num [cof6] <;> ring
theorem fac_18_15 (h r : ℝ) : ZPN209.dd h r 18 15 = (r^2+h^2-1) * cof6 h r 18 15 := by
  rw [e_dd_18_15]
  norm_num [cof6] <;> ring
theorem fac_18_16 (h r : ℝ) : ZPN209.dd h r 18 16 = (r^2+h^2-1) * cof6 h r 18 16 := by
  rw [e_dd_18_16]
  norm_num [cof6] <;> ring
theorem fac_18_17 (h r : ℝ) : ZPN209.dd h r 18 17 = (r^2+h^2-1) * cof6 h r 18 17 := by
  rw [e_dd_18_17]
  norm_num [cof6] <;> ring
theorem fac_18_18 (h r : ℝ) : ZPN209.dd h r 18 18 = (r^2+h^2-1) * cof6 h r 18 18 := by
  rw [e_dd_18_18]
  norm_num [cof6] <;> ring
theorem fac_18_19 (h r : ℝ) : ZPN209.dd h r 18 19 = (r^2+h^2-1) * cof6 h r 18 19 := by
  rw [e_dd_18_19]
  norm_num [cof6] <;> ring
theorem fac_18_20 (h r : ℝ) : ZPN209.dd h r 18 20 = (r^2+h^2-1) * cof6 h r 18 20 := by
  rw [e_dd_18_20]
  norm_num [cof6] <;> ring
theorem fac_18_21 (h r : ℝ) : ZPN209.dd h r 18 21 = (r^2+h^2-1) * cof6 h r 18 21 := by
  rw [e_dd_18_21]
  norm_num [cof6] <;> ring
theorem fac_18_22 (h r : ℝ) : ZPN209.dd h r 18 22 = (r^2+h^2-1) * cof6 h r 18 22 := by
  rw [e_dd_18_22]
  norm_num [cof6] <;> ring
theorem fac_18_23 (h r : ℝ) : ZPN209.dd h r 18 23 = (r^2+h^2-1) * cof6 h r 18 23 := by
  rw [e_dd_18_23]
  norm_num [cof6] <;> ring
theorem factor_row_18 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 18 j = (r^2+h^2-1) * cof6 h r 18 j := by
  fin_cases j
  · exact fac_18_0 h r
  · exact fac_18_1 h r
  · exact fac_18_2 h r
  · exact fac_18_3 h r
  · exact fac_18_4 h r
  · exact fac_18_5 h r
  · exact fac_18_6 h r
  · exact fac_18_7 h r
  · exact fac_18_8 h r
  · exact fac_18_9 h r
  · exact fac_18_10 h r
  · exact fac_18_11 h r
  · exact fac_18_12 h r
  · exact fac_18_13 h r
  · exact fac_18_14 h r
  · exact fac_18_15 h r
  · exact fac_18_16 h r
  · exact fac_18_17 h r
  · exact fac_18_18 h r
  · exact fac_18_19 h r
  · exact fac_18_20 h r
  · exact fac_18_21 h r
  · exact fac_18_22 h r
  · exact fac_18_23 h r
theorem fac_19_0 (h r : ℝ) : ZPN209.dd h r 19 0 = (r^2+h^2-1) * cof6 h r 19 0 := by
  rw [e_dd_19_0]
  norm_num [cof6] <;> ring
theorem fac_19_1 (h r : ℝ) : ZPN209.dd h r 19 1 = (r^2+h^2-1) * cof6 h r 19 1 := by
  rw [e_dd_19_1]
  norm_num [cof6] <;> ring
theorem fac_19_2 (h r : ℝ) : ZPN209.dd h r 19 2 = (r^2+h^2-1) * cof6 h r 19 2 := by
  rw [e_dd_19_2]
  norm_num [cof6] <;> ring
theorem fac_19_3 (h r : ℝ) : ZPN209.dd h r 19 3 = (r^2+h^2-1) * cof6 h r 19 3 := by
  rw [e_dd_19_3]
  norm_num [cof6] <;> ring
theorem fac_19_4 (h r : ℝ) : ZPN209.dd h r 19 4 = (r^2+h^2-1) * cof6 h r 19 4 := by
  rw [e_dd_19_4]
  norm_num [cof6] <;> ring
theorem fac_19_5 (h r : ℝ) : ZPN209.dd h r 19 5 = (r^2+h^2-1) * cof6 h r 19 5 := by
  rw [e_dd_19_5]
  norm_num [cof6] <;> ring
theorem fac_19_6 (h r : ℝ) : ZPN209.dd h r 19 6 = (r^2+h^2-1) * cof6 h r 19 6 := by
  rw [e_dd_19_6]
  norm_num [cof6] <;> ring
theorem fac_19_7 (h r : ℝ) : ZPN209.dd h r 19 7 = (r^2+h^2-1) * cof6 h r 19 7 := by
  rw [e_dd_19_7]
  norm_num [cof6] <;> ring
theorem fac_19_8 (h r : ℝ) : ZPN209.dd h r 19 8 = (r^2+h^2-1) * cof6 h r 19 8 := by
  rw [e_dd_19_8]
  norm_num [cof6] <;> ring
theorem fac_19_9 (h r : ℝ) : ZPN209.dd h r 19 9 = (r^2+h^2-1) * cof6 h r 19 9 := by
  rw [e_dd_19_9]
  norm_num [cof6] <;> ring
theorem fac_19_10 (h r : ℝ) : ZPN209.dd h r 19 10 = (r^2+h^2-1) * cof6 h r 19 10 := by
  rw [e_dd_19_10]
  norm_num [cof6] <;> ring
theorem fac_19_11 (h r : ℝ) : ZPN209.dd h r 19 11 = (r^2+h^2-1) * cof6 h r 19 11 := by
  rw [e_dd_19_11]
  norm_num [cof6] <;> ring
theorem fac_19_12 (h r : ℝ) : ZPN209.dd h r 19 12 = (r^2+h^2-1) * cof6 h r 19 12 := by
  rw [e_dd_19_12]
  norm_num [cof6] <;> ring
theorem fac_19_13 (h r : ℝ) : ZPN209.dd h r 19 13 = (r^2+h^2-1) * cof6 h r 19 13 := by
  rw [e_dd_19_13]
  norm_num [cof6] <;> ring
theorem fac_19_14 (h r : ℝ) : ZPN209.dd h r 19 14 = (r^2+h^2-1) * cof6 h r 19 14 := by
  rw [e_dd_19_14]
  norm_num [cof6] <;> ring
theorem fac_19_15 (h r : ℝ) : ZPN209.dd h r 19 15 = (r^2+h^2-1) * cof6 h r 19 15 := by
  rw [e_dd_19_15]
  norm_num [cof6] <;> ring
theorem fac_19_16 (h r : ℝ) : ZPN209.dd h r 19 16 = (r^2+h^2-1) * cof6 h r 19 16 := by
  rw [e_dd_19_16]
  norm_num [cof6] <;> ring
theorem fac_19_17 (h r : ℝ) : ZPN209.dd h r 19 17 = (r^2+h^2-1) * cof6 h r 19 17 := by
  rw [e_dd_19_17]
  norm_num [cof6] <;> ring
theorem fac_19_18 (h r : ℝ) : ZPN209.dd h r 19 18 = (r^2+h^2-1) * cof6 h r 19 18 := by
  rw [e_dd_19_18]
  norm_num [cof6] <;> ring
theorem fac_19_19 (h r : ℝ) : ZPN209.dd h r 19 19 = (r^2+h^2-1) * cof6 h r 19 19 := by
  rw [e_dd_19_19]
  norm_num [cof6] <;> ring
theorem fac_19_20 (h r : ℝ) : ZPN209.dd h r 19 20 = (r^2+h^2-1) * cof6 h r 19 20 := by
  rw [e_dd_19_20]
  norm_num [cof6] <;> ring
theorem fac_19_21 (h r : ℝ) : ZPN209.dd h r 19 21 = (r^2+h^2-1) * cof6 h r 19 21 := by
  rw [e_dd_19_21]
  norm_num [cof6] <;> ring
theorem fac_19_22 (h r : ℝ) : ZPN209.dd h r 19 22 = (r^2+h^2-1) * cof6 h r 19 22 := by
  rw [e_dd_19_22]
  norm_num [cof6] <;> ring
theorem fac_19_23 (h r : ℝ) : ZPN209.dd h r 19 23 = (r^2+h^2-1) * cof6 h r 19 23 := by
  rw [e_dd_19_23]
  norm_num [cof6] <;> ring
theorem factor_row_19 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 19 j = (r^2+h^2-1) * cof6 h r 19 j := by
  fin_cases j
  · exact fac_19_0 h r
  · exact fac_19_1 h r
  · exact fac_19_2 h r
  · exact fac_19_3 h r
  · exact fac_19_4 h r
  · exact fac_19_5 h r
  · exact fac_19_6 h r
  · exact fac_19_7 h r
  · exact fac_19_8 h r
  · exact fac_19_9 h r
  · exact fac_19_10 h r
  · exact fac_19_11 h r
  · exact fac_19_12 h r
  · exact fac_19_13 h r
  · exact fac_19_14 h r
  · exact fac_19_15 h r
  · exact fac_19_16 h r
  · exact fac_19_17 h r
  · exact fac_19_18 h r
  · exact fac_19_19 h r
  · exact fac_19_20 h r
  · exact fac_19_21 h r
  · exact fac_19_22 h r
  · exact fac_19_23 h r
theorem fac_20_0 (h r : ℝ) : ZPN209.dd h r 20 0 = (r^2+h^2-1) * cof6 h r 20 0 := by
  rw [e_dd_20_0]
  norm_num [cof6] <;> ring
theorem fac_20_1 (h r : ℝ) : ZPN209.dd h r 20 1 = (r^2+h^2-1) * cof6 h r 20 1 := by
  rw [e_dd_20_1]
  norm_num [cof6] <;> ring
theorem fac_20_2 (h r : ℝ) : ZPN209.dd h r 20 2 = (r^2+h^2-1) * cof6 h r 20 2 := by
  rw [e_dd_20_2]
  norm_num [cof6] <;> ring
theorem fac_20_3 (h r : ℝ) : ZPN209.dd h r 20 3 = (r^2+h^2-1) * cof6 h r 20 3 := by
  rw [e_dd_20_3]
  norm_num [cof6] <;> ring
theorem fac_20_4 (h r : ℝ) : ZPN209.dd h r 20 4 = (r^2+h^2-1) * cof6 h r 20 4 := by
  rw [e_dd_20_4]
  norm_num [cof6] <;> ring
theorem fac_20_5 (h r : ℝ) : ZPN209.dd h r 20 5 = (r^2+h^2-1) * cof6 h r 20 5 := by
  rw [e_dd_20_5]
  norm_num [cof6] <;> ring
theorem fac_20_6 (h r : ℝ) : ZPN209.dd h r 20 6 = (r^2+h^2-1) * cof6 h r 20 6 := by
  rw [e_dd_20_6]
  norm_num [cof6] <;> ring
theorem fac_20_7 (h r : ℝ) : ZPN209.dd h r 20 7 = (r^2+h^2-1) * cof6 h r 20 7 := by
  rw [e_dd_20_7]
  norm_num [cof6] <;> ring
theorem fac_20_8 (h r : ℝ) : ZPN209.dd h r 20 8 = (r^2+h^2-1) * cof6 h r 20 8 := by
  rw [e_dd_20_8]
  norm_num [cof6] <;> ring
theorem fac_20_9 (h r : ℝ) : ZPN209.dd h r 20 9 = (r^2+h^2-1) * cof6 h r 20 9 := by
  rw [e_dd_20_9]
  norm_num [cof6] <;> ring
theorem fac_20_10 (h r : ℝ) : ZPN209.dd h r 20 10 = (r^2+h^2-1) * cof6 h r 20 10 := by
  rw [e_dd_20_10]
  norm_num [cof6] <;> ring
theorem fac_20_11 (h r : ℝ) : ZPN209.dd h r 20 11 = (r^2+h^2-1) * cof6 h r 20 11 := by
  rw [e_dd_20_11]
  norm_num [cof6] <;> ring
theorem fac_20_12 (h r : ℝ) : ZPN209.dd h r 20 12 = (r^2+h^2-1) * cof6 h r 20 12 := by
  rw [e_dd_20_12]
  norm_num [cof6] <;> ring
theorem fac_20_13 (h r : ℝ) : ZPN209.dd h r 20 13 = (r^2+h^2-1) * cof6 h r 20 13 := by
  rw [e_dd_20_13]
  norm_num [cof6] <;> ring
theorem fac_20_14 (h r : ℝ) : ZPN209.dd h r 20 14 = (r^2+h^2-1) * cof6 h r 20 14 := by
  rw [e_dd_20_14]
  norm_num [cof6] <;> ring
theorem fac_20_15 (h r : ℝ) : ZPN209.dd h r 20 15 = (r^2+h^2-1) * cof6 h r 20 15 := by
  rw [e_dd_20_15]
  norm_num [cof6] <;> ring
theorem fac_20_16 (h r : ℝ) : ZPN209.dd h r 20 16 = (r^2+h^2-1) * cof6 h r 20 16 := by
  rw [e_dd_20_16]
  norm_num [cof6] <;> ring
theorem fac_20_17 (h r : ℝ) : ZPN209.dd h r 20 17 = (r^2+h^2-1) * cof6 h r 20 17 := by
  rw [e_dd_20_17]
  norm_num [cof6] <;> ring
theorem fac_20_18 (h r : ℝ) : ZPN209.dd h r 20 18 = (r^2+h^2-1) * cof6 h r 20 18 := by
  rw [e_dd_20_18]
  norm_num [cof6] <;> ring
theorem fac_20_19 (h r : ℝ) : ZPN209.dd h r 20 19 = (r^2+h^2-1) * cof6 h r 20 19 := by
  rw [e_dd_20_19]
  norm_num [cof6] <;> ring
theorem fac_20_20 (h r : ℝ) : ZPN209.dd h r 20 20 = (r^2+h^2-1) * cof6 h r 20 20 := by
  rw [e_dd_20_20]
  norm_num [cof6] <;> ring
theorem fac_20_21 (h r : ℝ) : ZPN209.dd h r 20 21 = (r^2+h^2-1) * cof6 h r 20 21 := by
  rw [e_dd_20_21]
  norm_num [cof6] <;> ring
theorem fac_20_22 (h r : ℝ) : ZPN209.dd h r 20 22 = (r^2+h^2-1) * cof6 h r 20 22 := by
  rw [e_dd_20_22]
  norm_num [cof6] <;> ring
theorem fac_20_23 (h r : ℝ) : ZPN209.dd h r 20 23 = (r^2+h^2-1) * cof6 h r 20 23 := by
  rw [e_dd_20_23]
  norm_num [cof6] <;> ring
theorem factor_row_20 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 20 j = (r^2+h^2-1) * cof6 h r 20 j := by
  fin_cases j
  · exact fac_20_0 h r
  · exact fac_20_1 h r
  · exact fac_20_2 h r
  · exact fac_20_3 h r
  · exact fac_20_4 h r
  · exact fac_20_5 h r
  · exact fac_20_6 h r
  · exact fac_20_7 h r
  · exact fac_20_8 h r
  · exact fac_20_9 h r
  · exact fac_20_10 h r
  · exact fac_20_11 h r
  · exact fac_20_12 h r
  · exact fac_20_13 h r
  · exact fac_20_14 h r
  · exact fac_20_15 h r
  · exact fac_20_16 h r
  · exact fac_20_17 h r
  · exact fac_20_18 h r
  · exact fac_20_19 h r
  · exact fac_20_20 h r
  · exact fac_20_21 h r
  · exact fac_20_22 h r
  · exact fac_20_23 h r
end CPhysZeroCartesianPolynomialRows18To20214
