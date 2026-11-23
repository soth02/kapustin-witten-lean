import L193E7x7
import DZBg2P
import DZBg4P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks24LowerAlgebra193
theorem encoded_2_33 (t : ℝ) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg2 3 3) t =
      1600 * ZP2Reduced.reduced t 31 31 := by
  change B557.pev (B557.pget BZB.P_zbg2 3 3) t =
    1600 * ZP2Reduced.C t 7 7
  simp only [ZP2Reduced.C, ZP2Reduced.diagonalD, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply]
  change B557.pev (B557.pget BZB.P_zbg2 3 3) t =
    1600 * (((1-t)^2)⁻¹ * ((1-t) *
      ((CPhysZeroFixedCorrection169Application.basis.transpose * ZP2Reduced.clearedU t * CPhysZeroFixedCorrection169Application.basis) 7 7 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t * CPhysZeroCorrectionBlock2PoleDivisibility165.p11.derivative.eval t -
          CPhysZeroCorrectionBlock2PoleDivisibility165.p11.eval t)) * (1-t)))
  rw [CPhysZeroBlocks24LowerAlgebra193.u_7_7]
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  norm_num [BZB.P_zbg2, B557.pget, B557.dz, B557.pev,
    CPhysZeroCorrectionBlock2PoleDivisibility165.p11,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlocks24LowerAlgebra193
