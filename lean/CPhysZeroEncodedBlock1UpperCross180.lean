import CPhysZeroEncodedBlock1Reduction180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock1Matching180
open CPhysZeroFixedCorrection169Application
theorem twin_encoded_arrays : BZB.P_zbg6 = BZB.P_zbg1 := by rfl
noncomputable def localH11 : Polynomial ℝ := (Polynomial.C (31/256 : ℝ) + Polynomial.X * (Polynomial.C (11/128 : ℝ) + Polynomial.X * (Polynomial.C (-1517/128 : ℝ) + Polynomial.X * (Polynomial.C (559/16 : ℝ) + Polynomial.X * (Polynomial.C (-3987/256 : ℝ) + Polynomial.X * (Polynomial.C (-8047/256 : ℝ) + Polynomial.X * (Polynomial.C (1355/128 : ℝ) + Polynomial.X * (Polynomial.C (1813/64 : ℝ) + Polynomial.X * (Polynomial.C (-1981/128 : ℝ) + Polynomial.X * 0)))))))))
theorem fixedH11_literal : fixedH1 1 1 = localH11 := by rfl
theorem gamma_4 : CPhysZeroCertificateBasis163.gammaR 4 = 2 := by rfl
theorem local_4 : localIndex 4 = 0 := by rfl
theorem eval_4_4 (t : ℝ) : evalMatrix t 4 4 = (CPhysZeroCorrectionBlock1PoleDivisibility165.h00).eval t := by rfl
theorem prime_4_4 (t : ℝ) : primeMatrix t 4 4 = (CPhysZeroCorrectionBlock1PoleDivisibility165.h00).derivative.eval t := by rfl
theorem eval_4_5 (t : ℝ) : evalMatrix t 4 5 = ((0 : Polynomial ℝ)).eval t := by rfl
theorem prime_4_5 (t : ℝ) : primeMatrix t 4 5 = ((0 : Polynomial ℝ)).derivative.eval t := by rfl
theorem gamma_5 : CPhysZeroCertificateBasis163.gammaR 5 = 2 := by rfl
theorem local_5 : localIndex 5 = 1 := by rfl
theorem eval_5_4 (t : ℝ) : evalMatrix t 5 4 = ((0 : Polynomial ℝ)).eval t := by rfl
theorem prime_5_4 (t : ℝ) : primeMatrix t 5 4 = ((0 : Polynomial ℝ)).derivative.eval t := by rfl
theorem eval_5_5 (t : ℝ) : evalMatrix t 5 5 = (localH11).eval t := by rfl
theorem prime_5_5 (t : ℝ) : primeMatrix t 5 5 = (localH11).derivative.eval t := by rfl
theorem gamma_18 : CPhysZeroCertificateBasis163.gammaR 18 = 2 := by rfl
theorem local_18 : localIndex 18 = 0 := by rfl
theorem eval_18_18 (t : ℝ) : evalMatrix t 18 18 = (CPhysZeroCorrectionBlock1PoleDivisibility165.h00).eval t := by rfl
theorem prime_18_18 (t : ℝ) : primeMatrix t 18 18 = (CPhysZeroCorrectionBlock1PoleDivisibility165.h00).derivative.eval t := by rfl
theorem eval_18_19 (t : ℝ) : evalMatrix t 18 19 = ((0 : Polynomial ℝ)).eval t := by rfl
theorem prime_18_19 (t : ℝ) : primeMatrix t 18 19 = ((0 : Polynomial ℝ)).derivative.eval t := by rfl
theorem gamma_19 : CPhysZeroCertificateBasis163.gammaR 19 = 2 := by rfl
theorem local_19 : localIndex 19 = 1 := by rfl
theorem eval_19_18 (t : ℝ) : evalMatrix t 19 18 = ((0 : Polynomial ℝ)).eval t := by rfl
theorem prime_19_18 (t : ℝ) : primeMatrix t 19 18 = ((0 : Polynomial ℝ)).derivative.eval t := by rfl
theorem eval_19_19 (t : ℝ) : evalMatrix t 19 19 = (localH11).eval t := by rfl
theorem prime_19_19 (t : ℝ) : primeMatrix t 19 19 = (localH11).derivative.eval t := by rfl

theorem encoded_upper_1_0_0 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg1 0 0) t = 1600 * upper t 4 4 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_4]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_1_0_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 0 2) t = 1600 * cross t 4 4 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_4_4, local_4]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem encoded_upper_1_0_1 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg1 0 1) t = 1600 * upper t 4 5 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_4]
  rw [if_neg (by decide)]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_1_0_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 0 3) t = 1600 * cross t 4 5 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_4_5, local_5]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem encoded_upper_1_1_0 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg1 1 0) t = 1600 * upper t 5 4 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_5]
  rw [if_neg (by decide)]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_1_1_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 1 2) t = 1600 * cross t 5 4 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_5_4, local_4]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem encoded_upper_1_1_1 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg1 1 1) t = 1600 * upper t 5 5 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_5]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_1_1_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg1 1 3) t = 1600 * cross t 5 5 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_5_5, local_5]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem encoded_upper_6_0_0 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg6 0 0) t = 1600 * upper t 18 18 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_18]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_6_0_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 0 2) t = 1600 * cross t 18 18 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_18_18, local_18]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem encoded_upper_6_0_1 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg6 0 1) t = 1600 * upper t 18 19 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_18]
  rw [if_neg (by decide)]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_6_0_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 0 3) t = 1600 * cross t 18 19 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_18_19, local_19]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem encoded_upper_6_1_0 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg6 1 0) t = 1600 * upper t 19 18 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_19]
  rw [if_neg (by decide)]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_6_1_0 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 1 2) t = 1600 * cross t 19 18 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_19_18, local_18]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring

theorem encoded_upper_6_1_1 (t : ℝ) :
  B557.pev (B557.pget BZB.P_zbg6 1 1) t = 1600 * upper t 19 19 := by
  simp only [upper, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, gamma_19]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev]
  <;> ring

theorem encoded_cross_6_1_1 (t : ℝ) (hm : 1-t ≠ 0) :
  B557.pev (B557.pget BZB.P_zbg6 1 3) t = 1600 * cross t 19 19 := by
  simp only [cross, delta, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, eval_19_19, local_19]
  norm_num [BZB.P_zbg1, BZB.P_zbg6, B557.pget, B557.dz, B557.pev,
    localH11, CPhysZeroCorrectionBlock1PoleDivisibility165.h00,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroEncodedBlock1Matching180
