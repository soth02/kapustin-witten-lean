import CPhysOutputPrincipalCoefficient106
import CPhysFrameMatrixActionAlgebra107
import CPhysFrameMatrixActionLinearity108

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysOutputTnPrincipalSplit115
theorem Tn_principal_split
    (n : ℤ) (g : KWCPhys363.P) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    KWCPhys363.Tn n g h =
      ((-(KWCPhys363.s h) : ℝ) : ℂ) •
          KWCPhys363.mv KWCPhys363.X (KWCPhys363.heightDeriv g h) +
        KWCPhys363.mv ((KWCPhys363.M h).transpose * KWCPhys363.C h)
          (KWCPhys363.angular n g h +
            (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L (KWCPhys363.extend g h)) +
        KWCPhys363.mv ((KWCPhys363.M h).transpose * KWCPhys363.V0 h)
          (KWCPhys363.extend g h) := by
  unfold KWCPhys363.Tn
  rw [CPhysFrameMatrixActionLinearity108.mv_add_vec,
    CPhysFrameMatrixActionLinearity108.mv_add_vec,
    ← CPhysFrameMatrixActionAlgebra107.mv_mul,
    ← CPhysFrameMatrixActionAlgebra107.mv_mul,
    ← CPhysFrameMatrixActionAlgebra107.mv_mul,
    CPhysOutputPrincipalCoefficient106.literal_output_principal_coefficient h hh0 hh1,
    CPhysFrameMatrixActionLinearity108.mv_smul_mat]
end CPhysOutputTnPrincipalSplit115
