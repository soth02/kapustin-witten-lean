import ZP2Reduced
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock2Matching180
theorem encoded_2_00 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 0 0) t =
      1600 * ZP2Reduced.reduced t 6 6 := by
  change B557.pev (B557.pget BZB.P_zbg2 0 0) t =
    1600 * ZP2Reduced.A t 6 6
  change B557.pev (B557.pget BZB.P_zbg2 0 0) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 2)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_01 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 0 1) t =
      1600 * ZP2Reduced.reduced t 6 7 := by
  change B557.pev (B557.pget BZB.P_zbg2 0 1) t =
    1600 * ZP2Reduced.A t 6 7
  change B557.pev (B557.pget BZB.P_zbg2 0 1) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 0)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_02 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 0 2) t =
      1600 * ZP2Reduced.reduced t 6 30 := by
  change B557.pev (B557.pget BZB.P_zbg2 0 2) t =
    1600 * ZP2Reduced.B t 6 6
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 0 2) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p00.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_03 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 0 3) t =
      1600 * ZP2Reduced.reduced t 6 31 := by
  change B557.pev (B557.pget BZB.P_zbg2 0 3) t =
    1600 * ZP2Reduced.B t 6 7
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 0 3) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_10 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 1 0) t =
      1600 * ZP2Reduced.reduced t 7 6 := by
  change B557.pev (B557.pget BZB.P_zbg2 1 0) t =
    1600 * ZP2Reduced.A t 7 6
  change B557.pev (B557.pget BZB.P_zbg2 1 0) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 0)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_11 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 1 1) t =
      1600 * ZP2Reduced.reduced t 7 7 := by
  change B557.pev (B557.pget BZB.P_zbg2 1 1) t =
    1600 * ZP2Reduced.A t 7 7
  change B557.pev (B557.pget BZB.P_zbg2 1 1) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 2)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_12 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 1 2) t =
      1600 * ZP2Reduced.reduced t 7 30 := by
  change B557.pev (B557.pget BZB.P_zbg2 1 2) t =
    1600 * ZP2Reduced.B t 7 6
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 1 2) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_13 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 1 3) t =
      1600 * ZP2Reduced.reduced t 7 31 := by
  change B557.pev (B557.pget BZB.P_zbg2 1 3) t =
    1600 * ZP2Reduced.B t 7 7
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 1 3) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p11.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_20 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 2 0) t =
      1600 * ZP2Reduced.reduced t 30 6 := by
  change B557.pev (B557.pget BZB.P_zbg2 2 0) t =
    1600 * ZP2Reduced.B t 6 6
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 2 0) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p00.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_21 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 2 1) t =
      1600 * ZP2Reduced.reduced t 30 7 := by
  change B557.pev (B557.pget BZB.P_zbg2 2 1) t =
    1600 * ZP2Reduced.B t 7 6
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 2 1) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_30 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 3 0) t =
      1600 * ZP2Reduced.reduced t 31 6 := by
  change B557.pev (B557.pget BZB.P_zbg2 3 0) t =
    1600 * ZP2Reduced.B t 6 7
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 3 0) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_2_31 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 3 1) t =
      1600 * ZP2Reduced.reduced t 31 7 := by
  change B557.pev (B557.pget BZB.P_zbg2 3 1) t =
    1600 * ZP2Reduced.B t 7 7
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg2 3 1) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p11.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_00 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 0 0) t =
      1600 * ZP2Reduced.reduced t 12 12 := by
  change B557.pev (B557.pget BZB.P_zbg4 0 0) t =
    1600 * ZP2Reduced.A t 12 12
  change B557.pev (B557.pget BZB.P_zbg4 0 0) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 2)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_01 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 0 1) t =
      1600 * ZP2Reduced.reduced t 12 13 := by
  change B557.pev (B557.pget BZB.P_zbg4 0 1) t =
    1600 * ZP2Reduced.A t 12 13
  change B557.pev (B557.pget BZB.P_zbg4 0 1) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 0)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_02 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 0 2) t =
      1600 * ZP2Reduced.reduced t 12 36 := by
  change B557.pev (B557.pget BZB.P_zbg4 0 2) t =
    1600 * ZP2Reduced.B t 12 12
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 0 2) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p00.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_03 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 0 3) t =
      1600 * ZP2Reduced.reduced t 12 37 := by
  change B557.pev (B557.pget BZB.P_zbg4 0 3) t =
    1600 * ZP2Reduced.B t 12 13
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 0 3) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_10 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 1 0) t =
      1600 * ZP2Reduced.reduced t 13 12 := by
  change B557.pev (B557.pget BZB.P_zbg4 1 0) t =
    1600 * ZP2Reduced.A t 13 12
  change B557.pev (B557.pget BZB.P_zbg4 1 0) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 0)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_11 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 1 1) t =
      1600 * ZP2Reduced.reduced t 13 13 := by
  change B557.pev (B557.pget BZB.P_zbg4 1 1) t =
    1600 * ZP2Reduced.A t 13 13
  change B557.pev (B557.pget BZB.P_zbg4 1 1) t = 1600 * (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2 * 2)
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_12 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 1 2) t =
      1600 * ZP2Reduced.reduced t 13 36 := by
  change B557.pev (B557.pget BZB.P_zbg4 1 2) t =
    1600 * ZP2Reduced.B t 13 12
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 1 2) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_13 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 1 3) t =
      1600 * ZP2Reduced.reduced t 13 37 := by
  change B557.pev (B557.pget BZB.P_zbg4 1 3) t =
    1600 * ZP2Reduced.B t 13 13
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 1 3) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p11.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_20 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 2 0) t =
      1600 * ZP2Reduced.reduced t 36 12 := by
  change B557.pev (B557.pget BZB.P_zbg4 2 0) t =
    1600 * ZP2Reduced.B t 12 12
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 2 0) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p00.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_21 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 2 1) t =
      1600 * ZP2Reduced.reduced t 36 13 := by
  change B557.pev (B557.pget BZB.P_zbg4 2 1) t =
    1600 * ZP2Reduced.B t 13 12
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 2 1) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * 1))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_30 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 3 0) t =
      1600 * ZP2Reduced.reduced t 37 12 := by
  change B557.pev (B557.pget BZB.P_zbg4 3 0) t =
    1600 * ZP2Reduced.B t 12 13
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 3 0) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p01.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

theorem encoded_4_31 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg4 3 1) t =
      1600 * ZP2Reduced.reduced t 37 13 := by
  change B557.pev (B557.pget BZB.P_zbg4 3 1) t =
    1600 * ZP2Reduced.B t 13 13
  simp only [ZP2Reduced.B, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  change B557.pev (B557.pget BZB.P_zbg4 3 1) t = 1600 * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) * (CPhysZeroCorrectionBlock2PoleDivisibility165.p11.eval t * (1-t)))
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg4, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p00,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p01,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  <;> field_simp [hm]
  <;> ring

end CPhysZeroEncodedBlock2Matching180
