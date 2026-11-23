import ZP2Expansion
import ZP2RowShadow
import ZP2Reduced
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlocks24LowerAlgebra193
theorem gram_factor (R : Mat24) :
    CPhysZeroFixedCorrection169Application.basis.transpose * (R.transpose * R) * CPhysZeroFixedCorrection169Application.basis = (R*CPhysZeroFixedCorrection169Application.basis).transpose * (R*CPhysZeroFixedCorrection169Application.basis) := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
theorem current_factor (R : Mat24) :
    CPhysZeroFixedCorrection169Application.basis.transpose * (X * R) * CPhysZeroFixedCorrection169Application.basis = (CPhysZeroFixedCorrection169Application.basis.transpose * X) * (R*CPhysZeroFixedCorrection169Application.basis) := by
  simp only [Matrix.mul_assoc]
end CPhysZeroBlocks24LowerAlgebra193
