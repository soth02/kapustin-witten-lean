import D11Scalar657
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657
noncomputable def scalar_11_2 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 0) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 0) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 0) + (1 / 2 : ℝ) * (ae z 2 4 0) + (1 / 2 : ℝ) * (ae z 2 7 0) + (-1 / 2 : ℝ) * (ae z 2 9 0) + (ae z 2 2 0) * 1 + (ae z 2 2 5) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 0) + (ae z 2 2 1) * (ae z 2 1 0) + (ae z 2 2 2) * (ae z 2 2 0) + (ae z 2 2 3) * (ae z 2 3 0) + (ae z 2 2 4) * (ae z 2 4 0) + (ae z 2 2 5) * (ae z 2 5 0) + (ae z 2 2 6) * (ae z 2 6 0) + (ae z 2 2 7) * (ae z 2 7 0) + (ae z 2 2 8) * (ae z 2 8 0) + (ae z 2 2 9) * (ae z 2 9 0))
theorem la_11_2 (z : ℝ) : (Λ * A48 z) 11 2 = (3 / 2 : ℝ) * (ae z 2 2 0) + (1 / 2 : ℝ) * (ae z 2 4 0) + (1 / 2 : ℝ) * (ae z 2 7 0) + (-1 / 2 : ℝ) * (ae z 2 9 0) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_2 (z : ℝ) : (A48 z * Λ) 11 2 = (ae z 2 2 0) * 1 + (ae z 2 2 5) * 1 := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_2 (z : ℝ) : (A48 z * A48 z) 11 2 = (ae z 2 2 0) * (ae z 2 0 0) + (ae z 2 2 1) * (ae z 2 1 0) + (ae z 2 2 2) * (ae z 2 2 0) + (ae z 2 2 3) * (ae z 2 3 0) + (ae z 2 2 4) * (ae z 2 4 0) + (ae z 2 2 5) * (ae z 2 5 0) + (ae z 2 2 6) * (ae z 2 6 0) + (ae z 2 2 7) * (ae z 2 7 0) + (ae z 2 2 8) * (ae z 2 8 0) + (ae z 2 2 9) * (ae z 2 9 0) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_2 (z : ℝ) : Pclear z 11 2 = scalar_11_2 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_2, al_11_2, aa_11_2]
  norm_num [scalar_11_2, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_4 (z : ℝ) : ℝ := (9 * d z ^ 20) * ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 1) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 1) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 1) + (1 / 2 : ℝ) * (ae z 2 4 1) + (1 / 2 : ℝ) * (ae z 2 7 1) + (-1 / 2 : ℝ) * (ae z 2 9 1) + (ae z 2 2 1) * 1 + (ae z 2 2 6) * (-1)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 1) + (ae z 2 2 1) * (ae z 2 1 1) + (ae z 2 2 2) * (ae z 2 2 1) + (ae z 2 2 3) * (ae z 2 3 1) + (ae z 2 2 4) * (ae z 2 4 1) + (ae z 2 2 5) * (ae z 2 5 1) + (ae z 2 2 6) * (ae z 2 6 1) + (ae z 2 2 7) * (ae z 2 7 1) + (ae z 2 2 8) * (ae z 2 8 1) + (ae z 2 2 9) * (ae z 2 9 1))
theorem la_11_4 (z : ℝ) : (Λ * A48 z) 11 4 = (3 / 2 : ℝ) * (ae z 2 2 1) + (1 / 2 : ℝ) * (ae z 2 4 1) + (1 / 2 : ℝ) * (ae z 2 7 1) + (-1 / 2 : ℝ) * (ae z 2 9 1) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_4 (z : ℝ) : (A48 z * Λ) 11 4 = (ae z 2 2 1) * 1 + (ae z 2 2 6) * (-1) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_4 (z : ℝ) : (A48 z * A48 z) 11 4 = (ae z 2 2 0) * (ae z 2 0 1) + (ae z 2 2 1) * (ae z 2 1 1) + (ae z 2 2 2) * (ae z 2 2 1) + (ae z 2 2 3) * (ae z 2 3 1) + (ae z 2 2 4) * (ae z 2 4 1) + (ae z 2 2 5) * (ae z 2 5 1) + (ae z 2 2 6) * (ae z 2 6 1) + (ae z 2 2 7) * (ae z 2 7 1) + (ae z 2 2 8) * (ae z 2 8 1) + (ae z 2 2 9) * (ae z 2 9 1) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_4 (z : ℝ) : Pclear z 11 4 = scalar_11_4 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_4, al_11_4, aa_11_4]
  norm_num [scalar_11_4, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_12 (z : ℝ) : ℝ := (9 * d z ^ 20) * ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 3) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 3) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 3) + (1 / 2 : ℝ) * (ae z 2 4 3) + (1 / 2 : ℝ) * (ae z 2 7 3) + (-1 / 2 : ℝ) * (ae z 2 9 3) + (ae z 2 2 3) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 3) + (ae z 2 2 1) * (ae z 2 1 3) + (ae z 2 2 2) * (ae z 2 2 3) + (ae z 2 2 3) * (ae z 2 3 3) + (ae z 2 2 4) * (ae z 2 4 3) + (ae z 2 2 5) * (ae z 2 5 3) + (ae z 2 2 6) * (ae z 2 6 3) + (ae z 2 2 7) * (ae z 2 7 3) + (ae z 2 2 8) * (ae z 2 8 3) + (ae z 2 2 9) * (ae z 2 9 3))
theorem la_11_12 (z : ℝ) : (Λ * A48 z) 11 12 = (3 / 2 : ℝ) * (ae z 2 2 3) + (1 / 2 : ℝ) * (ae z 2 4 3) + (1 / 2 : ℝ) * (ae z 2 7 3) + (-1 / 2 : ℝ) * (ae z 2 9 3) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_12 (z : ℝ) : (A48 z * Λ) 11 12 = (ae z 2 2 3) * 1 := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_12 (z : ℝ) : (A48 z * A48 z) 11 12 = (ae z 2 2 0) * (ae z 2 0 3) + (ae z 2 2 1) * (ae z 2 1 3) + (ae z 2 2 2) * (ae z 2 2 3) + (ae z 2 2 3) * (ae z 2 3 3) + (ae z 2 2 4) * (ae z 2 4 3) + (ae z 2 2 5) * (ae z 2 5 3) + (ae z 2 2 6) * (ae z 2 6 3) + (ae z 2 2 7) * (ae z 2 7 3) + (ae z 2 2 8) * (ae z 2 8 3) + (ae z 2 2 9) * (ae z 2 9 3) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_12 (z : ℝ) : Pclear z 11 12 = scalar_11_12 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_12, al_11_12, aa_11_12]
  norm_num [scalar_11_12, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_19 (z : ℝ) : ℝ := (9 * d z ^ 20) * (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 3 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * (-1) -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 4) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 4) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 4) + (1 / 2 : ℝ) * (ae z 2 4 4) + (1 / 2 : ℝ) * (ae z 2 7 4) + (-1 / 2 : ℝ) * (ae z 2 9 4) + (ae z 2 2 2) * (1 / 2 : ℝ) + (ae z 2 2 4) * (3 / 2 : ℝ) + (ae z 2 2 7) * (1 / 2 : ℝ) + (ae z 2 2 9) * (-1 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 4) + (ae z 2 2 1) * (ae z 2 1 4) + (ae z 2 2 2) * (ae z 2 2 4) + (ae z 2 2 3) * (ae z 2 3 4) + (ae z 2 2 4) * (ae z 2 4 4) + (ae z 2 2 5) * (ae z 2 5 4) + (ae z 2 2 6) * (ae z 2 6 4) + (ae z 2 2 7) * (ae z 2 7 4) + (ae z 2 2 8) * (ae z 2 8 4) + (ae z 2 2 9) * (ae z 2 9 4))
theorem la_11_19 (z : ℝ) : (Λ * A48 z) 11 19 = (3 / 2 : ℝ) * (ae z 2 2 4) + (1 / 2 : ℝ) * (ae z 2 4 4) + (1 / 2 : ℝ) * (ae z 2 7 4) + (-1 / 2 : ℝ) * (ae z 2 9 4) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_19 (z : ℝ) : (A48 z * Λ) 11 19 = (ae z 2 2 2) * (1 / 2 : ℝ) + (ae z 2 2 4) * (3 / 2 : ℝ) + (ae z 2 2 7) * (1 / 2 : ℝ) + (ae z 2 2 9) * (-1 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_19 (z : ℝ) : (A48 z * A48 z) 11 19 = (ae z 2 2 0) * (ae z 2 0 4) + (ae z 2 2 1) * (ae z 2 1 4) + (ae z 2 2 2) * (ae z 2 2 4) + (ae z 2 2 3) * (ae z 2 3 4) + (ae z 2 2 4) * (ae z 2 4 4) + (ae z 2 2 5) * (ae z 2 5 4) + (ae z 2 2 6) * (ae z 2 6 4) + (ae z 2 2 7) * (ae z 2 7 4) + (ae z 2 2 8) * (ae z 2 8 4) + (ae z 2 2 9) * (ae z 2 9 4) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_19 (z : ℝ) : Pclear z 11 19 = scalar_11_19 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_19, al_11_19, aa_11_19]
  norm_num [scalar_11_19, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_25 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 5) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 5) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 5) + (1 / 2 : ℝ) * (ae z 2 4 5) + (1 / 2 : ℝ) * (ae z 2 7 5) + (-1 / 2 : ℝ) * (ae z 2 9 5) + (ae z 2 2 0) * 1 + (ae z 2 2 5) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 5) + (ae z 2 2 1) * (ae z 2 1 5) + (ae z 2 2 2) * (ae z 2 2 5) + (ae z 2 2 3) * (ae z 2 3 5) + (ae z 2 2 4) * (ae z 2 4 5) + (ae z 2 2 5) * (ae z 2 5 5) + (ae z 2 2 6) * (ae z 2 6 5) + (ae z 2 2 7) * (ae z 2 7 5) + (ae z 2 2 8) * (ae z 2 8 5) + (ae z 2 2 9) * (ae z 2 9 5))
theorem la_11_25 (z : ℝ) : (Λ * A48 z) 11 25 = (3 / 2 : ℝ) * (ae z 2 2 5) + (1 / 2 : ℝ) * (ae z 2 4 5) + (1 / 2 : ℝ) * (ae z 2 7 5) + (-1 / 2 : ℝ) * (ae z 2 9 5) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_25 (z : ℝ) : (A48 z * Λ) 11 25 = (ae z 2 2 0) * 1 + (ae z 2 2 5) * 1 := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_25 (z : ℝ) : (A48 z * A48 z) 11 25 = (ae z 2 2 0) * (ae z 2 0 5) + (ae z 2 2 1) * (ae z 2 1 5) + (ae z 2 2 2) * (ae z 2 2 5) + (ae z 2 2 3) * (ae z 2 3 5) + (ae z 2 2 4) * (ae z 2 4 5) + (ae z 2 2 5) * (ae z 2 5 5) + (ae z 2 2 6) * (ae z 2 6 5) + (ae z 2 2 7) * (ae z 2 7 5) + (ae z 2 2 8) * (ae z 2 8 5) + (ae z 2 2 9) * (ae z 2 9 5) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_25 (z : ℝ) : Pclear z 11 25 = scalar_11_25 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_25, al_11_25, aa_11_25]
  norm_num [scalar_11_25, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_29 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 6) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 6) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 6) + (1 / 2 : ℝ) * (ae z 2 4 6) + (1 / 2 : ℝ) * (ae z 2 7 6) + (-1 / 2 : ℝ) * (ae z 2 9 6) + (ae z 2 2 1) * (-1) + (ae z 2 2 6) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 6) + (ae z 2 2 1) * (ae z 2 1 6) + (ae z 2 2 2) * (ae z 2 2 6) + (ae z 2 2 3) * (ae z 2 3 6) + (ae z 2 2 4) * (ae z 2 4 6) + (ae z 2 2 5) * (ae z 2 5 6) + (ae z 2 2 6) * (ae z 2 6 6) + (ae z 2 2 7) * (ae z 2 7 6) + (ae z 2 2 8) * (ae z 2 8 6) + (ae z 2 2 9) * (ae z 2 9 6))
theorem la_11_29 (z : ℝ) : (Λ * A48 z) 11 29 = (3 / 2 : ℝ) * (ae z 2 2 6) + (1 / 2 : ℝ) * (ae z 2 4 6) + (1 / 2 : ℝ) * (ae z 2 7 6) + (-1 / 2 : ℝ) * (ae z 2 9 6) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_29 (z : ℝ) : (A48 z * Λ) 11 29 = (ae z 2 2 1) * (-1) + (ae z 2 2 6) * 1 := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_29 (z : ℝ) : (A48 z * A48 z) 11 29 = (ae z 2 2 0) * (ae z 2 0 6) + (ae z 2 2 1) * (ae z 2 1 6) + (ae z 2 2 2) * (ae z 2 2 6) + (ae z 2 2 3) * (ae z 2 3 6) + (ae z 2 2 4) * (ae z 2 4 6) + (ae z 2 2 5) * (ae z 2 5 6) + (ae z 2 2 6) * (ae z 2 6 6) + (ae z 2 2 7) * (ae z 2 7 6) + (ae z 2 2 8) * (ae z 2 8 6) + (ae z 2 2 9) * (ae z 2 9 6) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_29 (z : ℝ) : Pclear z 11 29 = scalar_11_29 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_29, al_11_29, aa_11_29]
  norm_num [scalar_11_29, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_34 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 3 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * (-1) -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 7) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 7) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 7) + (1 / 2 : ℝ) * (ae z 2 4 7) + (1 / 2 : ℝ) * (ae z 2 7 7) + (-1 / 2 : ℝ) * (ae z 2 9 7) + (ae z 2 2 2) * (1 / 2 : ℝ) + (ae z 2 2 4) * (1 / 2 : ℝ) + (ae z 2 2 7) * (3 / 2 : ℝ) + (ae z 2 2 9) * (-1 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 7) + (ae z 2 2 1) * (ae z 2 1 7) + (ae z 2 2 2) * (ae z 2 2 7) + (ae z 2 2 3) * (ae z 2 3 7) + (ae z 2 2 4) * (ae z 2 4 7) + (ae z 2 2 5) * (ae z 2 5 7) + (ae z 2 2 6) * (ae z 2 6 7) + (ae z 2 2 7) * (ae z 2 7 7) + (ae z 2 2 8) * (ae z 2 8 7) + (ae z 2 2 9) * (ae z 2 9 7))
theorem la_11_34 (z : ℝ) : (Λ * A48 z) 11 34 = (3 / 2 : ℝ) * (ae z 2 2 7) + (1 / 2 : ℝ) * (ae z 2 4 7) + (1 / 2 : ℝ) * (ae z 2 7 7) + (-1 / 2 : ℝ) * (ae z 2 9 7) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_34 (z : ℝ) : (A48 z * Λ) 11 34 = (ae z 2 2 2) * (1 / 2 : ℝ) + (ae z 2 2 4) * (1 / 2 : ℝ) + (ae z 2 2 7) * (3 / 2 : ℝ) + (ae z 2 2 9) * (-1 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_34 (z : ℝ) : (A48 z * A48 z) 11 34 = (ae z 2 2 0) * (ae z 2 0 7) + (ae z 2 2 1) * (ae z 2 1 7) + (ae z 2 2 2) * (ae z 2 2 7) + (ae z 2 2 3) * (ae z 2 3 7) + (ae z 2 2 4) * (ae z 2 4 7) + (ae z 2 2 5) * (ae z 2 5 7) + (ae z 2 2 6) * (ae z 2 6 7) + (ae z 2 2 7) * (ae z 2 7 7) + (ae z 2 2 8) * (ae z 2 8 7) + (ae z 2 2 9) * (ae z 2 9 7) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_34 (z : ℝ) : Pclear z 11 34 = scalar_11_34 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_34, al_11_34, aa_11_34]
  norm_num [scalar_11_34, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_39 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 8) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 8) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 8) + (1 / 2 : ℝ) * (ae z 2 4 8) + (1 / 2 : ℝ) * (ae z 2 7 8) + (-1 / 2 : ℝ) * (ae z 2 9 8) + (ae z 2 2 8) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 8) + (ae z 2 2 1) * (ae z 2 1 8) + (ae z 2 2 2) * (ae z 2 2 8) + (ae z 2 2 3) * (ae z 2 3 8) + (ae z 2 2 4) * (ae z 2 4 8) + (ae z 2 2 5) * (ae z 2 5 8) + (ae z 2 2 6) * (ae z 2 6 8) + (ae z 2 2 7) * (ae z 2 7 8) + (ae z 2 2 8) * (ae z 2 8 8) + (ae z 2 2 9) * (ae z 2 9 8))
theorem la_11_39 (z : ℝ) : (Λ * A48 z) 11 39 = (3 / 2 : ℝ) * (ae z 2 2 8) + (1 / 2 : ℝ) * (ae z 2 4 8) + (1 / 2 : ℝ) * (ae z 2 7 8) + (-1 / 2 : ℝ) * (ae z 2 9 8) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_39 (z : ℝ) : (A48 z * Λ) 11 39 = (ae z 2 2 8) * 1 := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_39 (z : ℝ) : (A48 z * A48 z) 11 39 = (ae z 2 2 0) * (ae z 2 0 8) + (ae z 2 2 1) * (ae z 2 1 8) + (ae z 2 2 2) * (ae z 2 2 8) + (ae z 2 2 3) * (ae z 2 3 8) + (ae z 2 2 4) * (ae z 2 4 8) + (ae z 2 2 5) * (ae z 2 5 8) + (ae z 2 2 6) * (ae z 2 6 8) + (ae z 2 2 7) * (ae z 2 7 8) + (ae z 2 2 8) * (ae z 2 8 8) + (ae z 2 2 9) * (ae z 2 9 8) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_39 (z : ℝ) : Pclear z 11 39 = scalar_11_39 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_39, al_11_39, aa_11_39]
  norm_num [scalar_11_39, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_11_44 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * (-3) +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 9) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 9) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 9) + (1 / 2 : ℝ) * (ae z 2 4 9) + (1 / 2 : ℝ) * (ae z 2 7 9) + (-1 / 2 : ℝ) * (ae z 2 9 9) + (ae z 2 2 2) * (-1 / 2 : ℝ) + (ae z 2 2 4) * (-1 / 2 : ℝ) + (ae z 2 2 7) * (-1 / 2 : ℝ) + (ae z 2 2 9) * (3 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 9) + (ae z 2 2 1) * (ae z 2 1 9) + (ae z 2 2 2) * (ae z 2 2 9) + (ae z 2 2 3) * (ae z 2 3 9) + (ae z 2 2 4) * (ae z 2 4 9) + (ae z 2 2 5) * (ae z 2 5 9) + (ae z 2 2 6) * (ae z 2 6 9) + (ae z 2 2 7) * (ae z 2 7 9) + (ae z 2 2 8) * (ae z 2 8 9) + (ae z 2 2 9) * (ae z 2 9 9))
theorem la_11_44 (z : ℝ) : (Λ * A48 z) 11 44 = (3 / 2 : ℝ) * (ae z 2 2 9) + (1 / 2 : ℝ) * (ae z 2 4 9) + (1 / 2 : ℝ) * (ae z 2 7 9) + (-1 / 2 : ℝ) * (ae z 2 9 9) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_44 (z : ℝ) : (A48 z * Λ) 11 44 = (ae z 2 2 2) * (-1 / 2 : ℝ) + (ae z 2 2 4) * (-1 / 2 : ℝ) + (ae z 2 2 7) * (-1 / 2 : ℝ) + (ae z 2 2 9) * (3 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_44 (z : ℝ) : (A48 z * A48 z) 11 44 = (ae z 2 2 0) * (ae z 2 0 9) + (ae z 2 2 1) * (ae z 2 1 9) + (ae z 2 2 2) * (ae z 2 2 9) + (ae z 2 2 3) * (ae z 2 3 9) + (ae z 2 2 4) * (ae z 2 4 9) + (ae z 2 2 5) * (ae z 2 5 9) + (ae z 2 2 6) * (ae z 2 6 9) + (ae z 2 2 7) * (ae z 2 7 9) + (ae z 2 2 8) * (ae z 2 8 9) + (ae z 2 2 9) * (ae z 2 9 9) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_44 (z : ℝ) : Pclear z 11 44 = scalar_11_44 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_44, al_11_44, aa_11_44]
  norm_num [scalar_11_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_1 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 0) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 0) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 0) + (1 / 2 : ℝ) * (ae z 1 4 0) + (3 / 2 : ℝ) * (ae z 1 7 0) + (1 / 2 : ℝ) * (ae z 1 9 0) + (ae z 1 7 0) * 1 + (ae z 1 7 5) * (-1)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 0) + (ae z 1 7 1) * (ae z 1 1 0) + (ae z 1 7 2) * (ae z 1 2 0) + (ae z 1 7 3) * (ae z 1 3 0) + (ae z 1 7 4) * (ae z 1 4 0) + (ae z 1 7 5) * (ae z 1 5 0) + (ae z 1 7 6) * (ae z 1 6 0) + (ae z 1 7 7) * (ae z 1 7 0) + (ae z 1 7 8) * (ae z 1 8 0) + (ae z 1 7 9) * (ae z 1 9 0))
theorem la_35_1 (z : ℝ) : (Λ * A48 z) 35 1 = (-1 / 2 : ℝ) * (ae z 1 2 0) + (1 / 2 : ℝ) * (ae z 1 4 0) + (3 / 2 : ℝ) * (ae z 1 7 0) + (1 / 2 : ℝ) * (ae z 1 9 0) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_1 (z : ℝ) : (A48 z * Λ) 35 1 = (ae z 1 7 0) * 1 + (ae z 1 7 5) * (-1) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_1 (z : ℝ) : (A48 z * A48 z) 35 1 = (ae z 1 7 0) * (ae z 1 0 0) + (ae z 1 7 1) * (ae z 1 1 0) + (ae z 1 7 2) * (ae z 1 2 0) + (ae z 1 7 3) * (ae z 1 3 0) + (ae z 1 7 4) * (ae z 1 4 0) + (ae z 1 7 5) * (ae z 1 5 0) + (ae z 1 7 6) * (ae z 1 6 0) + (ae z 1 7 7) * (ae z 1 7 0) + (ae z 1 7 8) * (ae z 1 8 0) + (ae z 1 7 9) * (ae z 1 9 0) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_1 (z : ℝ) : Pclear z 35 1 = scalar_35_1 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_1, al_35_1, aa_35_1]
  norm_num [scalar_35_1, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_5 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 1) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 1) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 1) + (1 / 2 : ℝ) * (ae z 1 4 1) + (3 / 2 : ℝ) * (ae z 1 7 1) + (1 / 2 : ℝ) * (ae z 1 9 1) + (ae z 1 7 1) * 1 + (ae z 1 7 6) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 1) + (ae z 1 7 1) * (ae z 1 1 1) + (ae z 1 7 2) * (ae z 1 2 1) + (ae z 1 7 3) * (ae z 1 3 1) + (ae z 1 7 4) * (ae z 1 4 1) + (ae z 1 7 5) * (ae z 1 5 1) + (ae z 1 7 6) * (ae z 1 6 1) + (ae z 1 7 7) * (ae z 1 7 1) + (ae z 1 7 8) * (ae z 1 8 1) + (ae z 1 7 9) * (ae z 1 9 1))
theorem la_35_5 (z : ℝ) : (Λ * A48 z) 35 5 = (-1 / 2 : ℝ) * (ae z 1 2 1) + (1 / 2 : ℝ) * (ae z 1 4 1) + (3 / 2 : ℝ) * (ae z 1 7 1) + (1 / 2 : ℝ) * (ae z 1 9 1) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_5 (z : ℝ) : (A48 z * Λ) 35 5 = (ae z 1 7 1) * 1 + (ae z 1 7 6) * 1 := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_5 (z : ℝ) : (A48 z * A48 z) 35 5 = (ae z 1 7 0) * (ae z 1 0 1) + (ae z 1 7 1) * (ae z 1 1 1) + (ae z 1 7 2) * (ae z 1 2 1) + (ae z 1 7 3) * (ae z 1 3 1) + (ae z 1 7 4) * (ae z 1 4 1) + (ae z 1 7 5) * (ae z 1 5 1) + (ae z 1 7 6) * (ae z 1 6 1) + (ae z 1 7 7) * (ae z 1 7 1) + (ae z 1 7 8) * (ae z 1 8 1) + (ae z 1 7 9) * (ae z 1 9 1) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_5 (z : ℝ) : Pclear z 35 5 = scalar_35_5 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_5, al_35_5, aa_35_5]
  norm_num [scalar_35_5, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_10 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * (-3) +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 1 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 2) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 2) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 2) + (1 / 2 : ℝ) * (ae z 1 4 2) + (3 / 2 : ℝ) * (ae z 1 7 2) + (1 / 2 : ℝ) * (ae z 1 9 2) + (ae z 1 7 2) * (3 / 2 : ℝ) + (ae z 1 7 4) * (-1 / 2 : ℝ) + (ae z 1 7 7) * (-1 / 2 : ℝ) + (ae z 1 7 9) * (-1 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 2) + (ae z 1 7 1) * (ae z 1 1 2) + (ae z 1 7 2) * (ae z 1 2 2) + (ae z 1 7 3) * (ae z 1 3 2) + (ae z 1 7 4) * (ae z 1 4 2) + (ae z 1 7 5) * (ae z 1 5 2) + (ae z 1 7 6) * (ae z 1 6 2) + (ae z 1 7 7) * (ae z 1 7 2) + (ae z 1 7 8) * (ae z 1 8 2) + (ae z 1 7 9) * (ae z 1 9 2))
theorem la_35_10 (z : ℝ) : (Λ * A48 z) 35 10 = (-1 / 2 : ℝ) * (ae z 1 2 2) + (1 / 2 : ℝ) * (ae z 1 4 2) + (3 / 2 : ℝ) * (ae z 1 7 2) + (1 / 2 : ℝ) * (ae z 1 9 2) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_10 (z : ℝ) : (A48 z * Λ) 35 10 = (ae z 1 7 2) * (3 / 2 : ℝ) + (ae z 1 7 4) * (-1 / 2 : ℝ) + (ae z 1 7 7) * (-1 / 2 : ℝ) + (ae z 1 7 9) * (-1 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_10 (z : ℝ) : (A48 z * A48 z) 35 10 = (ae z 1 7 0) * (ae z 1 0 2) + (ae z 1 7 1) * (ae z 1 1 2) + (ae z 1 7 2) * (ae z 1 2 2) + (ae z 1 7 3) * (ae z 1 3 2) + (ae z 1 7 4) * (ae z 1 4 2) + (ae z 1 7 5) * (ae z 1 5 2) + (ae z 1 7 6) * (ae z 1 6 2) + (ae z 1 7 7) * (ae z 1 7 2) + (ae z 1 7 8) * (ae z 1 8 2) + (ae z 1 7 9) * (ae z 1 9 2) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_10 (z : ℝ) : Pclear z 35 10 = scalar_35_10 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_10, al_35_10, aa_35_10]
  norm_num [scalar_35_10, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_15 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 3) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 3) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 3) + (1 / 2 : ℝ) * (ae z 1 4 3) + (3 / 2 : ℝ) * (ae z 1 7 3) + (1 / 2 : ℝ) * (ae z 1 9 3) + (ae z 1 7 3) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 3) + (ae z 1 7 1) * (ae z 1 1 3) + (ae z 1 7 2) * (ae z 1 2 3) + (ae z 1 7 3) * (ae z 1 3 3) + (ae z 1 7 4) * (ae z 1 4 3) + (ae z 1 7 5) * (ae z 1 5 3) + (ae z 1 7 6) * (ae z 1 6 3) + (ae z 1 7 7) * (ae z 1 7 3) + (ae z 1 7 8) * (ae z 1 8 3) + (ae z 1 7 9) * (ae z 1 9 3))
theorem la_35_15 (z : ℝ) : (Λ * A48 z) 35 15 = (-1 / 2 : ℝ) * (ae z 1 2 3) + (1 / 2 : ℝ) * (ae z 1 4 3) + (3 / 2 : ℝ) * (ae z 1 7 3) + (1 / 2 : ℝ) * (ae z 1 9 3) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_15 (z : ℝ) : (A48 z * Λ) 35 15 = (ae z 1 7 3) * 1 := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_15 (z : ℝ) : (A48 z * A48 z) 35 15 = (ae z 1 7 0) * (ae z 1 0 3) + (ae z 1 7 1) * (ae z 1 1 3) + (ae z 1 7 2) * (ae z 1 2 3) + (ae z 1 7 3) * (ae z 1 3 3) + (ae z 1 7 4) * (ae z 1 4 3) + (ae z 1 7 5) * (ae z 1 5 3) + (ae z 1 7 6) * (ae z 1 6 3) + (ae z 1 7 7) * (ae z 1 7 3) + (ae z 1 7 8) * (ae z 1 8 3) + (ae z 1 7 9) * (ae z 1 9 3) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_15 (z : ℝ) : Pclear z 35 15 = scalar_35_15 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_15, al_35_15, aa_35_15]
  norm_num [scalar_35_15, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_20 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 3 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 4) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 4) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 4) + (1 / 2 : ℝ) * (ae z 1 4 4) + (3 / 2 : ℝ) * (ae z 1 7 4) + (1 / 2 : ℝ) * (ae z 1 9 4) + (ae z 1 7 2) * (-1 / 2 : ℝ) + (ae z 1 7 4) * (3 / 2 : ℝ) + (ae z 1 7 7) * (1 / 2 : ℝ) + (ae z 1 7 9) * (1 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 4) + (ae z 1 7 1) * (ae z 1 1 4) + (ae z 1 7 2) * (ae z 1 2 4) + (ae z 1 7 3) * (ae z 1 3 4) + (ae z 1 7 4) * (ae z 1 4 4) + (ae z 1 7 5) * (ae z 1 5 4) + (ae z 1 7 6) * (ae z 1 6 4) + (ae z 1 7 7) * (ae z 1 7 4) + (ae z 1 7 8) * (ae z 1 8 4) + (ae z 1 7 9) * (ae z 1 9 4))
theorem la_35_20 (z : ℝ) : (Λ * A48 z) 35 20 = (-1 / 2 : ℝ) * (ae z 1 2 4) + (1 / 2 : ℝ) * (ae z 1 4 4) + (3 / 2 : ℝ) * (ae z 1 7 4) + (1 / 2 : ℝ) * (ae z 1 9 4) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_20 (z : ℝ) : (A48 z * Λ) 35 20 = (ae z 1 7 2) * (-1 / 2 : ℝ) + (ae z 1 7 4) * (3 / 2 : ℝ) + (ae z 1 7 7) * (1 / 2 : ℝ) + (ae z 1 7 9) * (1 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_20 (z : ℝ) : (A48 z * A48 z) 35 20 = (ae z 1 7 0) * (ae z 1 0 4) + (ae z 1 7 1) * (ae z 1 1 4) + (ae z 1 7 2) * (ae z 1 2 4) + (ae z 1 7 3) * (ae z 1 3 4) + (ae z 1 7 4) * (ae z 1 4 4) + (ae z 1 7 5) * (ae z 1 5 4) + (ae z 1 7 6) * (ae z 1 6 4) + (ae z 1 7 7) * (ae z 1 7 4) + (ae z 1 7 8) * (ae z 1 8 4) + (ae z 1 7 9) * (ae z 1 9 4) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_20 (z : ℝ) : Pclear z 35 20 = scalar_35_20 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_20, al_35_20, aa_35_20]
  norm_num [scalar_35_20, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_26 (z : ℝ) : ℝ := (9 * d z ^ 20) * (0) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 5) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 5) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 5) + (1 / 2 : ℝ) * (ae z 1 4 5) + (3 / 2 : ℝ) * (ae z 1 7 5) + (1 / 2 : ℝ) * (ae z 1 9 5) + (ae z 1 7 0) * (-1) + (ae z 1 7 5) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 5) + (ae z 1 7 1) * (ae z 1 1 5) + (ae z 1 7 2) * (ae z 1 2 5) + (ae z 1 7 3) * (ae z 1 3 5) + (ae z 1 7 4) * (ae z 1 4 5) + (ae z 1 7 5) * (ae z 1 5 5) + (ae z 1 7 6) * (ae z 1 6 5) + (ae z 1 7 7) * (ae z 1 7 5) + (ae z 1 7 8) * (ae z 1 8 5) + (ae z 1 7 9) * (ae z 1 9 5))
theorem la_35_26 (z : ℝ) : (Λ * A48 z) 35 26 = (-1 / 2 : ℝ) * (ae z 1 2 5) + (1 / 2 : ℝ) * (ae z 1 4 5) + (3 / 2 : ℝ) * (ae z 1 7 5) + (1 / 2 : ℝ) * (ae z 1 9 5) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_26 (z : ℝ) : (A48 z * Λ) 35 26 = (ae z 1 7 0) * (-1) + (ae z 1 7 5) * 1 := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_26 (z : ℝ) : (A48 z * A48 z) 35 26 = (ae z 1 7 0) * (ae z 1 0 5) + (ae z 1 7 1) * (ae z 1 1 5) + (ae z 1 7 2) * (ae z 1 2 5) + (ae z 1 7 3) * (ae z 1 3 5) + (ae z 1 7 4) * (ae z 1 4 5) + (ae z 1 7 5) * (ae z 1 5 5) + (ae z 1 7 6) * (ae z 1 6 5) + (ae z 1 7 7) * (ae z 1 7 5) + (ae z 1 7 8) * (ae z 1 8 5) + (ae z 1 7 9) * (ae z 1 9 5) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_26 (z : ℝ) : Pclear z 35 26 = scalar_35_26 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_26, al_35_26, aa_35_26]
  norm_num [scalar_35_26, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_28 (z : ℝ) : ℝ := (9 * d z ^ 20) * ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 6) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 6) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 6) + (1 / 2 : ℝ) * (ae z 1 4 6) + (3 / 2 : ℝ) * (ae z 1 7 6) + (1 / 2 : ℝ) * (ae z 1 9 6) + (ae z 1 7 1) * 1 + (ae z 1 7 6) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 6) + (ae z 1 7 1) * (ae z 1 1 6) + (ae z 1 7 2) * (ae z 1 2 6) + (ae z 1 7 3) * (ae z 1 3 6) + (ae z 1 7 4) * (ae z 1 4 6) + (ae z 1 7 5) * (ae z 1 5 6) + (ae z 1 7 6) * (ae z 1 6 6) + (ae z 1 7 7) * (ae z 1 7 6) + (ae z 1 7 8) * (ae z 1 8 6) + (ae z 1 7 9) * (ae z 1 9 6))
theorem la_35_28 (z : ℝ) : (Λ * A48 z) 35 28 = (-1 / 2 : ℝ) * (ae z 1 2 6) + (1 / 2 : ℝ) * (ae z 1 4 6) + (3 / 2 : ℝ) * (ae z 1 7 6) + (1 / 2 : ℝ) * (ae z 1 9 6) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_28 (z : ℝ) : (A48 z * Λ) 35 28 = (ae z 1 7 1) * 1 + (ae z 1 7 6) * 1 := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_28 (z : ℝ) : (A48 z * A48 z) 35 28 = (ae z 1 7 0) * (ae z 1 0 6) + (ae z 1 7 1) * (ae z 1 1 6) + (ae z 1 7 2) * (ae z 1 2 6) + (ae z 1 7 3) * (ae z 1 3 6) + (ae z 1 7 4) * (ae z 1 4 6) + (ae z 1 7 5) * (ae z 1 5 6) + (ae z 1 7 6) * (ae z 1 6 6) + (ae z 1 7 7) * (ae z 1 7 6) + (ae z 1 7 8) * (ae z 1 8 6) + (ae z 1 7 9) * (ae z 1 9 6) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_28 (z : ℝ) : Pclear z 35 28 = scalar_35_28 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_28, al_35_28, aa_35_28]
  norm_num [scalar_35_28, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_35 (z : ℝ) : ℝ := (9 * d z ^ 20) * (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 7 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 1 +
      (48 * z ^ 2 * k z * d z ^ 20) * (-1) -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * (-1) +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 7) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 7) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 7) + (1 / 2 : ℝ) * (ae z 1 4 7) + (3 / 2 : ℝ) * (ae z 1 7 7) + (1 / 2 : ℝ) * (ae z 1 9 7) + (ae z 1 7 2) * (-1 / 2 : ℝ) + (ae z 1 7 4) * (1 / 2 : ℝ) + (ae z 1 7 7) * (3 / 2 : ℝ) + (ae z 1 7 9) * (1 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 7) + (ae z 1 7 1) * (ae z 1 1 7) + (ae z 1 7 2) * (ae z 1 2 7) + (ae z 1 7 3) * (ae z 1 3 7) + (ae z 1 7 4) * (ae z 1 4 7) + (ae z 1 7 5) * (ae z 1 5 7) + (ae z 1 7 6) * (ae z 1 6 7) + (ae z 1 7 7) * (ae z 1 7 7) + (ae z 1 7 8) * (ae z 1 8 7) + (ae z 1 7 9) * (ae z 1 9 7))
theorem la_35_35 (z : ℝ) : (Λ * A48 z) 35 35 = (-1 / 2 : ℝ) * (ae z 1 2 7) + (1 / 2 : ℝ) * (ae z 1 4 7) + (3 / 2 : ℝ) * (ae z 1 7 7) + (1 / 2 : ℝ) * (ae z 1 9 7) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_35 (z : ℝ) : (A48 z * Λ) 35 35 = (ae z 1 7 2) * (-1 / 2 : ℝ) + (ae z 1 7 4) * (1 / 2 : ℝ) + (ae z 1 7 7) * (3 / 2 : ℝ) + (ae z 1 7 9) * (1 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_35 (z : ℝ) : (A48 z * A48 z) 35 35 = (ae z 1 7 0) * (ae z 1 0 7) + (ae z 1 7 1) * (ae z 1 1 7) + (ae z 1 7 2) * (ae z 1 2 7) + (ae z 1 7 3) * (ae z 1 3 7) + (ae z 1 7 4) * (ae z 1 4 7) + (ae z 1 7 5) * (ae z 1 5 7) + (ae z 1 7 6) * (ae z 1 6 7) + (ae z 1 7 7) * (ae z 1 7 7) + (ae z 1 7 8) * (ae z 1 8 7) + (ae z 1 7 9) * (ae z 1 9 7) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_35 (z : ℝ) : Pclear z 35 35 = scalar_35_35 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_35, al_35_35, aa_35_35]
  norm_num [scalar_35_35, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_36 (z : ℝ) : ℝ := (9 * d z ^ 20) * ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 0 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * 0 -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 8) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 8) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 8) + (1 / 2 : ℝ) * (ae z 1 4 8) + (3 / 2 : ℝ) * (ae z 1 7 8) + (1 / 2 : ℝ) * (ae z 1 9 8) + (ae z 1 7 8) * 1) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 8) + (ae z 1 7 1) * (ae z 1 1 8) + (ae z 1 7 2) * (ae z 1 2 8) + (ae z 1 7 3) * (ae z 1 3 8) + (ae z 1 7 4) * (ae z 1 4 8) + (ae z 1 7 5) * (ae z 1 5 8) + (ae z 1 7 6) * (ae z 1 6 8) + (ae z 1 7 7) * (ae z 1 7 8) + (ae z 1 7 8) * (ae z 1 8 8) + (ae z 1 7 9) * (ae z 1 9 8))
theorem la_35_36 (z : ℝ) : (Λ * A48 z) 35 36 = (-1 / 2 : ℝ) * (ae z 1 2 8) + (1 / 2 : ℝ) * (ae z 1 4 8) + (3 / 2 : ℝ) * (ae z 1 7 8) + (1 / 2 : ℝ) * (ae z 1 9 8) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_36 (z : ℝ) : (A48 z * Λ) 35 36 = (ae z 1 7 8) * 1 := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_36 (z : ℝ) : (A48 z * A48 z) 35 36 = (ae z 1 7 0) * (ae z 1 0 8) + (ae z 1 7 1) * (ae z 1 1 8) + (ae z 1 7 2) * (ae z 1 2 8) + (ae z 1 7 3) * (ae z 1 3 8) + (ae z 1 7 4) * (ae z 1 4 8) + (ae z 1 7 5) * (ae z 1 5 8) + (ae z 1 7 6) * (ae z 1 6 8) + (ae z 1 7 7) * (ae z 1 7 8) + (ae z 1 7 8) * (ae z 1 8 8) + (ae z 1 7 9) * (ae z 1 9 8) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_36 (z : ℝ) : Pclear z 35 36 = scalar_35_36 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_36, al_35_36, aa_35_36]
  norm_num [scalar_35_36, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
noncomputable def scalar_35_43 (z : ℝ) : ℝ := (9 * d z ^ 20) * (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 3 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 0 +
      (48 * z ^ 2 * k z * d z ^ 20) * (-1) -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * 0 +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 1 7 9) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 1 7 9) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((-1 / 2 : ℝ) * (ae z 1 2 9) + (1 / 2 : ℝ) * (ae z 1 4 9) + (3 / 2 : ℝ) * (ae z 1 7 9) + (1 / 2 : ℝ) * (ae z 1 9 9) + (ae z 1 7 2) * (-1 / 2 : ℝ) + (ae z 1 7 4) * (1 / 2 : ℝ) + (ae z 1 7 7) * (1 / 2 : ℝ) + (ae z 1 7 9) * (3 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 1 7 0) * (ae z 1 0 9) + (ae z 1 7 1) * (ae z 1 1 9) + (ae z 1 7 2) * (ae z 1 2 9) + (ae z 1 7 3) * (ae z 1 3 9) + (ae z 1 7 4) * (ae z 1 4 9) + (ae z 1 7 5) * (ae z 1 5 9) + (ae z 1 7 6) * (ae z 1 6 9) + (ae z 1 7 7) * (ae z 1 7 9) + (ae z 1 7 8) * (ae z 1 8 9) + (ae z 1 7 9) * (ae z 1 9 9))
theorem la_35_43 (z : ℝ) : (Λ * A48 z) 35 43 = (-1 / 2 : ℝ) * (ae z 1 2 9) + (1 / 2 : ℝ) * (ae z 1 4 9) + (3 / 2 : ℝ) * (ae z 1 7 9) + (1 / 2 : ℝ) * (ae z 1 9 9) := by
  simp only [Matrix.mul_apply, lam_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_10, a48_20, a48_35, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_35_43 (z : ℝ) : (A48 z * Λ) 35 43 = (ae z 1 7 2) * (-1 / 2 : ℝ) + (ae z 1 7 4) * (1 / 2 : ℝ) + (ae z 1 7 7) * (1 / 2 : ℝ) + (ae z 1 7 9) * (3 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_1, lam_5, lam_10, lam_15, lam_20, lam_26, lam_28, lam_35, lam_36, lam_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_35_43 (z : ℝ) : (A48 z * A48 z) 35 43 = (ae z 1 7 0) * (ae z 1 0 9) + (ae z 1 7 1) * (ae z 1 1 9) + (ae z 1 7 2) * (ae z 1 2 9) + (ae z 1 7 3) * (ae z 1 3 9) + (ae z 1 7 4) * (ae z 1 4 9) + (ae z 1 7 5) * (ae z 1 5 9) + (ae z 1 7 6) * (ae z 1 6 9) + (ae z 1 7 7) * (ae z 1 7 9) + (ae z 1 7 8) * (ae z 1 8 9) + (ae z 1 7 9) * (ae z 1 9 9) := by
  simp only [Matrix.mul_apply, a48_35]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_1, a48_5, a48_10, a48_15, a48_20, a48_26, a48_28, a48_35, a48_36, a48_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_35_43 (z : ℝ) : Pclear z 35 43 = scalar_35_43 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_35, ang_35, ll_35, mode_35, lam_35, a48_35, b48_35, la_35_43, al_35_43, aa_35_43]
  norm_num [scalar_35_43, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod] <;> first | rfl | (left; ring) | ring
end CPhysUnit557DenseRows11Polynomial657
