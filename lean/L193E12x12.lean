import L193Common
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks24LowerAlgebra193
open ZP2Expansion ZP2RowShadow ZP2Shadow
theorem gram_12_12 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
      CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 12 12 = (18) + (738*t^2) + (4236*t^4) + (1214*t^6) + (-12412*t^8) + (1214*t^10) + (4236*t^12) + (738*t^14) + (18*t^16) := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, column_12, column_12]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, col_12_0, col_12_1, col_12_2, col_12_3, col_12_4, col_12_5, col_12_6, col_12_7, col_12_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem w_12_12 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 12 12 = (-6) + (-120*t^2) + (252*t^4) + (-120*t^6) + (-6*t^8) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_12, column_12]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow12, col_12_0, col_12_1, col_12_2, col_12_3, col_12_4, col_12_5, col_12_6, col_12_7, col_12_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem wp_12_12 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numeratorp t) * CPhysZeroFixedCorrection169Application.basis) 12 12 = (-240*t^1) + (1008*t^3) + (-720*t^5) + (-48*t^7) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_12, columnp_12]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow12, col_12_0, col_12_1, col_12_2, col_12_3, col_12_4, col_12_5, col_12_6, col_12_7, col_12_8, Matrix.cons_val,
    fp0,fp1,fp2,fp3,fp4,fp5,fp6,fp7,fp8]
  <;> ring
theorem gg_12_12 : (CPhysZeroFixedCorrection169Application.basis.transpose * (G.transpose * G) * CPhysZeroFixedCorrection169Application.basis) 12 12 = 0 := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, gcolR_12, gcolR_12]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, gcol12, gcol12, Matrix.cons_val]
theorem ii_12_12 : (CPhysZeroFixedCorrection169Application.basis.transpose * (1:Mat24) * CPhysZeroFixedCorrection169Application.basis) 12 12 = 2 := by
  rw [Matrix.mul_one, CPhysZeroPhysicalScaledCongruence176.basis_gram, Matrix.diagonal_apply_eq]
  rfl
theorem u_12_12 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ZP2Reduced.clearedU t * CPhysZeroFixedCorrection169Application.basis) 12 12 = ((-9/25:ℝ)) + ((44031/25:ℝ)*t^2) + ((-5542/25:ℝ)*t^4) + ((-42447/25:ℝ)*t^6) + ((7934/25:ℝ)*t^8) + ((-42447/25:ℝ)*t^10) + ((-5542/25:ℝ)*t^12) + ((44031/25:ℝ)*t^14) + ((-9/25:ℝ)*t^16) := by
  simp only [ZP2Reduced.clearedU, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gram_12_12, w_12_12, wp_12_12, gg_12_12, ii_12_12]
  ring
end CPhysZeroBlocks24LowerAlgebra193
