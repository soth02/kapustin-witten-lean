import Row42Physical
import Row42Products
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557DenseRow18Imag336
open CPhysUnit557DenseRows18Polynomial285

-- A row evaluation of Pclear only: it supplies no Q correspondence premise.
theorem pclear42_compact (z : ℝ) (j : Fin 48) :
    Pclear z 42 j =
      (9 * (d z)^20) *
        rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 42 j +
      (4 * α * z^2 * (k z)^2 * (d z)^18) *
        ((CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 42 j +
          2 * Λ 42 j + (1 : Matrix (Fin 48) (Fin 48) ℝ) 42 j) +
      ((α/4 - δ) * (k z)^2 * (d z)^20) * (1 : Matrix (Fin 48) (Fin 48) ℝ) 42 j +
      (4 * z^2 * (k z)^2 * (d z)^9 * (2 * (d z)^2 - 16*z^2)) * A48 z 42 j +
      (8 * z^3 * (b z)^2 * (k z)^2 * (d z)^8) * B48 z 42 j -
      (16 * z^4 * (k z)^2 * (d z)^9) * (A48 z * Λ) 42 j -
      (16 * z^4 * (b z)^2 * (k z)^2 / α) * (A48 z * A48 z) 42 j := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, current42, ll42, lambdaA42_zero]
  ring

end CPhysUnit557DenseRow18Imag336
