import ZGEMain192
import CPhysZeroEncodedBlock3LowerPartial180
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180
theorem owned_reduced_lower_entry (t : ℝ) (a b : Fin 8) :
    reduced t (Fin.natAdd 24 (ix a)) (Fin.natAdd 24 (ix b)) =
      ((1-t)^2)⁻¹ *
        ((if CPhysZeroFixedCorrection169Application.localIndex (ix a) = 0
          then (1 : ℝ) else 1-t) *
          (gram t a b - (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
            (t*CPhysZeroFixedCorrection169Application.primeMatrix t (ix a) (ix b) -
              CPhysZeroFixedCorrection169Application.evalMatrix t (ix a) (ix b)))) *
        (if CPhysZeroFixedCorrection169Application.localIndex (ix b) = 0
          then (1 : ℝ) else 1-t) := by
  have hg := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M a b) (clearU_gram t)
  dsimp only [Matrix.submatrix_apply] at hg
  simp only [reduced, CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_right,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  rw [hg]
  simp only [mul_assoc]
end CPhysZeroBlock35LowerMatching192
