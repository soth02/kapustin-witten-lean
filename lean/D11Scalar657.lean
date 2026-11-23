import D11Port657PhysicalRows
import D11Port657Correction
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657
noncomputable def scalar_11_11 (z : ℝ) : ℝ := (9 * d z ^ 20) * (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 7 +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) * 1 +
      (48 * z ^ 2 * k z * d z ^ 20) * (-1) -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * (-1) +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * (ae z 2 2 2) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * (be z 2 2 2) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * ((3 / 2 : ℝ) * (ae z 2 2 2) + (1 / 2 : ℝ) * (ae z 2 4 2) + (1 / 2 : ℝ) * (ae z 2 7 2) + (-1 / 2 : ℝ) * (ae z 2 9 2) + (ae z 2 2 2) * (3 / 2 : ℝ) + (ae z 2 2 4) * (1 / 2 : ℝ) + (ae z 2 2 7) * (1 / 2 : ℝ) + (ae z 2 2 9) * (-1 / 2 : ℝ)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * ((ae z 2 2 0) * (ae z 2 0 2) + (ae z 2 2 1) * (ae z 2 1 2) + (ae z 2 2 2) * (ae z 2 2 2) + (ae z 2 2 3) * (ae z 2 3 2) + (ae z 2 2 4) * (ae z 2 4 2) + (ae z 2 2 5) * (ae z 2 5 2) + (ae z 2 2 6) * (ae z 2 6 2) + (ae z 2 2 7) * (ae z 2 7 2) + (ae z 2 2 8) * (ae z 2 8 2) + (ae z 2 2 9) * (ae z 2 9 2))
theorem la_11_11 (z : ℝ) : (Λ * A48 z) 11 11 = (3 / 2 : ℝ) * (ae z 2 2 2) + (1 / 2 : ℝ) * (ae z 2 4 2) + (1 / 2 : ℝ) * (ae z 2 7 2) + (-1 / 2 : ℝ) * (ae z 2 9 2) := by
  simp only [Matrix.mul_apply, lam_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_11, a48_19, a48_34, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem al_11_11 (z : ℝ) : (A48 z * Λ) 11 11 = (ae z 2 2 2) * (3 / 2 : ℝ) + (ae z 2 2 4) * (1 / 2 : ℝ) + (ae z 2 2 7) * (1 / 2 : ℝ) + (ae z 2 2 9) * (-1 / 2 : ℝ) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_2, lam_4, lam_11, lam_12, lam_19, lam_25, lam_29, lam_34, lam_39, lam_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem aa_11_11 (z : ℝ) : (A48 z * A48 z) 11 11 = (ae z 2 2 0) * (ae z 2 0 2) + (ae z 2 2 1) * (ae z 2 1 2) + (ae z 2 2 2) * (ae z 2 2 2) + (ae z 2 2 3) * (ae z 2 3 2) + (ae z 2 2 4) * (ae z 2 4 2) + (ae z 2 2 5) * (ae z 2 5 2) + (ae z 2 2 6) * (ae z 2 6 2) + (ae z 2 2 7) * (ae z 2 7 2) + (ae z 2 2 8) * (ae z 2 8 2) + (ae z 2 2 9) * (ae z 2 9 2) := by
  simp only [Matrix.mul_apply, a48_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [a48_2, a48_4, a48_11, a48_12, a48_19, a48_25, a48_29, a48_34, a48_39, a48_44, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem physical_11_11 (z : ℝ) : Pclear z 11 11 = scalar_11_11 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, n_11, ang_11, ll_11, mode_11, lam_11, a48_11, b48_11, la_11_11, al_11_11, aa_11_11]
  norm_num [scalar_11_11, Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  left
  ring
end CPhysUnit557DenseRows11Polynomial657
