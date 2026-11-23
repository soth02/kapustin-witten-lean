import L193Common
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks24LowerAlgebra193
open ZP2Expansion ZP2RowShadow ZP2Shadow
theorem gram_13_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
      CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 13 13 = (18) + (594*t^2) + (1164*t^4) + (-562*t^6) + (5764*t^8) + (-562*t^10) + (1164*t^12) + (594*t^14) + (18*t^16) := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, column_13, column_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, col_13_0, col_13_1, col_13_2, col_13_3, col_13_4, col_13_5, col_13_6, col_13_7, col_13_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem w_13_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numerator t) * CPhysZeroFixedCorrection169Application.basis) 13 13 = (6) + (96*t^2) + (-332*t^4) + (96*t^6) + (6*t^8) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_13, column_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow13, col_13_0, col_13_1, col_13_2, col_13_3, col_13_4, col_13_5, col_13_6, col_13_7, col_13_8, Matrix.cons_val,
    f0,f1,f2,f3,f4,f5,f6,f7,f8]
  <;> ring
theorem wp_13_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numeratorp t) * CPhysZeroFixedCorrection169Application.basis) 13 13 = (192*t^1) + (-1328*t^3) + (576*t^5) + (48*t^7) := by
  rw [current_factor]
  rw [Matrix.mul_apply]
  simp only [xrowR_13, columnp_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, xrow13, col_13_0, col_13_1, col_13_2, col_13_3, col_13_4, col_13_5, col_13_6, col_13_7, col_13_8, Matrix.cons_val,
    fp0,fp1,fp2,fp3,fp4,fp5,fp6,fp7,fp8]
  <;> ring
theorem gg_13_13 : (CPhysZeroFixedCorrection169Application.basis.transpose * (G.transpose * G) * CPhysZeroFixedCorrection169Application.basis) 13 13 = 2 := by
  rw [gram_factor]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, gcolR_13, gcolR_13]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, gcol13, gcol13, Matrix.cons_val]
theorem ii_13_13 : (CPhysZeroFixedCorrection169Application.basis.transpose * (1:Mat24) * CPhysZeroFixedCorrection169Application.basis) 13 13 = 2 := by
  rw [Matrix.mul_one, CPhysZeroPhysicalScaledCongruence176.basis_gram, Matrix.diagonal_apply_eq]
  rfl
theorem u_13_13 (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * ZP2Reduced.clearedU t * CPhysZeroFixedCorrection169Application.basis) 13 13 = ((1791/25:ℝ)) + ((5199/5:ℝ)*t^2) + ((291746/25:ℝ)*t^4) + ((15393/5:ℝ)*t^6) + ((-77498/5:ℝ)*t^8) + ((15393/5:ℝ)*t^10) + ((291746/25:ℝ)*t^12) + ((5199/5:ℝ)*t^14) + ((1791/25:ℝ)*t^16) := by
  simp only [ZP2Reduced.clearedU, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gram_13_13, w_13_13, wp_13_13, gg_13_13, ii_13_13]
  ring
end CPhysZeroBlocks24LowerAlgebra193
