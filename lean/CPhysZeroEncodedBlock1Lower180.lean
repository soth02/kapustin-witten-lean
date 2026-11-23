import CPhysZeroEncodedBlock1Grams180
import CPhysZeroEncodedBlock1UpperCross180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock1Matching180
open CPhysZeroFixedCorrection169Application

theorem cleared_gram_4_4 (t : ℝ) : (basis.transpose*clearedU t*basis) 4 4 = 1791/25*t^16 + 36831/25*t^14 + 155258/25*t^12 - 35247/25*t^10 - 317266/25*t^8 - 35247/25*t^6 + 155258/25*t^4 + 36831/25*t^2 + 1791/25 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_4_4,
    gram_numerator_4_4, gram_numeratorp_4_4, gram_G_4_4]
  simp only [Matrix.diagonal_apply, gamma_4]
  norm_num
  <;> ring

theorem encoded_lower_1_0_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 2 2) t = 1600 * lower t 4 4 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_4, local_4]
  rw [cleared_gram_4_4]
  rw [prime_4_4, eval_4_4]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem cleared_gram_4_5 (t : ℝ) : (basis.transpose*clearedU t*basis) 4 5 = 0 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_4_5,
    gram_numerator_4_5, gram_numeratorp_4_5, gram_G_4_5]
  simp only [Matrix.diagonal_apply, gamma_4]
  rw [if_neg (by decide)]
  norm_num
  <;> ring

theorem encoded_lower_1_0_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 2 3) t = 1600 * lower t 4 5 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_4, local_5]
  rw [cleared_gram_4_5]
  rw [prime_4_5, eval_4_5]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem cleared_gram_5_4 (t : ℝ) : (basis.transpose*clearedU t*basis) 5 4 = 0 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_5_4,
    gram_numerator_5_4, gram_numeratorp_5_4, gram_G_5_4]
  simp only [Matrix.diagonal_apply, gamma_5]
  rw [if_neg (by decide)]
  norm_num
  <;> ring

theorem encoded_lower_1_1_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 3 2) t = 1600 * lower t 5 4 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_5, local_4]
  rw [cleared_gram_5_4]
  rw [prime_5_4, eval_5_4]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem cleared_gram_5_5 (t : ℝ) : (basis.transpose*clearedU t*basis) 5 5 = -9/25*t^16 + 6639/5*t^14 + 130946/25*t^12 + 13953/5*t^10 - 12458/5*t^8 + 13953/5*t^6 + 130946/25*t^4 + 6639/5*t^2 - 9/25 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_5_5,
    gram_numerator_5_5, gram_numeratorp_5_5, gram_G_5_5]
  simp only [Matrix.diagonal_apply, gamma_5]
  norm_num
  <;> ring

theorem encoded_lower_1_1_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 3 3) t = 1600 * lower t 5 5 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_5, local_5]
  rw [cleared_gram_5_5]
  rw [prime_5_5, eval_5_5]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem cleared_gram_18_18 (t : ℝ) : (basis.transpose*clearedU t*basis) 18 18 = 1791/25*t^16 + 36831/25*t^14 + 155258/25*t^12 - 35247/25*t^10 - 317266/25*t^8 - 35247/25*t^6 + 155258/25*t^4 + 36831/25*t^2 + 1791/25 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_18_18,
    gram_numerator_18_18, gram_numeratorp_18_18, gram_G_18_18]
  simp only [Matrix.diagonal_apply, gamma_18]
  norm_num
  <;> ring

theorem encoded_lower_6_0_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 2 2) t = 1600 * lower t 18 18 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_18, local_18]
  rw [cleared_gram_18_18]
  rw [prime_18_18, eval_18_18]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem cleared_gram_18_19 (t : ℝ) : (basis.transpose*clearedU t*basis) 18 19 = 0 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_18_19,
    gram_numerator_18_19, gram_numeratorp_18_19, gram_G_18_19]
  simp only [Matrix.diagonal_apply, gamma_18]
  rw [if_neg (by decide)]
  norm_num
  <;> ring

theorem encoded_lower_6_0_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 2 3) t = 1600 * lower t 18 19 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_18, local_19]
  rw [cleared_gram_18_19]
  rw [prime_18_19, eval_18_19]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem cleared_gram_19_18 (t : ℝ) : (basis.transpose*clearedU t*basis) 19 18 = 0 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_19_18,
    gram_numerator_19_18, gram_numeratorp_19_18, gram_G_19_18]
  simp only [Matrix.diagonal_apply, gamma_19]
  rw [if_neg (by decide)]
  norm_num
  <;> ring

theorem encoded_lower_6_1_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 3 2) t = 1600 * lower t 19 18 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_19, local_18]
  rw [cleared_gram_19_18]
  rw [prime_19_18, eval_19_18]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem cleared_gram_19_19 (t : ℝ) : (basis.transpose*clearedU t*basis) 19 19 = -9/25*t^16 + 6639/5*t^14 + 130946/25*t^12 + 13953/5*t^10 - 12458/5*t^8 + 13953/5*t^6 + 130946/25*t^4 + 6639/5*t^2 - 9/25 := by
  simp only [clearedU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [CPhysZeroPhysicalScaledCongruence176.basis_gram]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_N_19_19,
    gram_numerator_19_19, gram_numeratorp_19_19, gram_G_19_19]
  simp only [Matrix.diagonal_apply, gamma_19]
  norm_num
  <;> ring

theorem encoded_lower_6_1_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 3 3) t = 1600 * lower t 19 19 := by
  simp only [lower, delta, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, local_19, local_19]
  rw [cleared_gram_19_19]
  rw [prime_19_19, eval_19_19]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroEncodedBlock1Matching180
