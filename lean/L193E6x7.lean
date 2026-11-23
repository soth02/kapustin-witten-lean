import L193Common
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks24LowerAlgebra193
open ZP2Expansion ZP2RowShadow ZP2Shadow
theorem gram_6_7 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
      CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 6 7 = (-72*t^3) + (2664*t^5) + (6704*t^7) + (-6704*t^9) + (-2664*t^11) + (72*t^13) := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, column_6, column_7]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, col_6_0, col_6_1, col_6_2, col_6_3, col_6_4, col_6_5, col_6_6, col_6_7, col_6_8, col_7_0, col_7_1, col_7_2, col_7_3, col_7_4, col_7_5, col_7_6, col_7_7, col_7_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem w_6_7 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 6 7 = (6*t^1) + (-242*t^3) + (242*t^5) + (-6*t^7) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_6, column_7]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow6, col_6_0, col_6_1, col_6_2, col_6_3, col_6_4, col_6_5, col_6_6, col_6_7, col_6_8, col_7_0, col_7_1, col_7_2, col_7_3, col_7_4, col_7_5, col_7_6, col_7_7, col_7_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem wp_6_7 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numeratorp t) * CPhysZeroFixedCorrection169Application.basis) 6 7 = (6) + (-726*t^2) + (1210*t^4) + (-42*t^6) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_6, columnp_7]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow6, col_6_0, col_6_1, col_6_2, col_6_3, col_6_4, col_6_5, col_6_6, col_6_7, col_6_8, col_7_0, col_7_1, col_7_2, col_7_3, col_7_4, col_7_5, col_7_6, col_7_7, col_7_8, Matrix.cons_val,
    fp0,fp1,fp2,fp3,fp4,fp5,fp6,fp7,fp8]
  <;> ring
theorem gg_6_7 : (CPhysZeroFixedCorrection169Application.basis.transpose * (G.transpose * G) * CPhysZeroFixedCorrection169Application.basis) 6 7 = 0 := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, gcolR_6, gcolR_7]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, gcol6, gcol7, Matrix.cons_val]
theorem ii_6_7 : (CPhysZeroFixedCorrection169Application.basis.transpose * (1:Mat24) * CPhysZeroFixedCorrection169Application.basis) 6 7 = 0 := by
  rw [Matrix.mul_one, CPhysZeroPhysicalScaledCongruence176.basis_gram, Matrix.diagonal_apply_ne _ (by decide)]
theorem u_6_7 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ZP2Reduced.clearedU t * CPhysZeroFixedCorrection169Application.basis) 6 7 = (3072*t^3) + (-3072*t^5) + (-6144*t^7) + (6144*t^9) + (3072*t^11) + (-3072*t^13) := by
  simp only [ZP2Reduced.clearedU, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gram_6_7, w_6_7, wp_6_7, gg_6_7, ii_6_7]
  ring
end CPhysZeroBlocks24LowerAlgebra193
