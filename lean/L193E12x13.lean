import L193Common
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks24LowerAlgebra193
open ZP2Expansion ZP2RowShadow ZP2Shadow
theorem gram_12_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
      CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 12 13 = (-72*t^3) + (2664*t^5) + (6704*t^7) + (-6704*t^9) + (-2664*t^11) + (72*t^13) := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, column_12, column_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, col_12_0, col_12_1, col_12_2, col_12_3, col_12_4, col_12_5, col_12_6, col_12_7, col_12_8, col_13_0, col_13_1, col_13_2, col_13_3, col_13_4, col_13_5, col_13_6, col_13_7, col_13_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem w_12_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 12 13 = (6*t^1) + (-242*t^3) + (242*t^5) + (-6*t^7) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_12, column_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow12, col_12_0, col_12_1, col_12_2, col_12_3, col_12_4, col_12_5, col_12_6, col_12_7, col_12_8, col_13_0, col_13_1, col_13_2, col_13_3, col_13_4, col_13_5, col_13_6, col_13_7, col_13_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem wp_12_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numeratorp t) * CPhysZeroFixedCorrection169Application.basis) 12 13 = (6) + (-726*t^2) + (1210*t^4) + (-42*t^6) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_12, columnp_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow12, col_12_0, col_12_1, col_12_2, col_12_3, col_12_4, col_12_5, col_12_6, col_12_7, col_12_8, col_13_0, col_13_1, col_13_2, col_13_3, col_13_4, col_13_5, col_13_6, col_13_7, col_13_8, Matrix.cons_val,
    fp0,fp1,fp2,fp3,fp4,fp5,fp6,fp7,fp8]
  <;> ring
theorem gg_12_13 : (CPhysZeroFixedCorrection169Application.basis.transpose * (G.transpose * G) * CPhysZeroFixedCorrection169Application.basis) 12 13 = 0 := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, gcolR_12, gcolR_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, gcol12, gcol13, Matrix.cons_val]
theorem ii_12_13 : (CPhysZeroFixedCorrection169Application.basis.transpose * (1:Mat24) * CPhysZeroFixedCorrection169Application.basis) 12 13 = 0 := by
  rw [Matrix.mul_one, CPhysZeroPhysicalScaledCongruence176.basis_gram, Matrix.diagonal_apply_ne _ (by decide)]
theorem u_12_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ZP2Reduced.clearedU t * CPhysZeroFixedCorrection169Application.basis) 12 13 = (3072*t^3) + (-3072*t^5) + (-6144*t^7) + (6144*t^9) + (3072*t^11) + (-3072*t^13) := by
  simp only [ZP2Reduced.clearedU, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gram_12_13, w_12_13, wp_12_13, gg_12_13, ii_12_13]
  ring
end CPhysZeroBlocks24LowerAlgebra193
