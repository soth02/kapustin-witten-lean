import Derivative532
import Controls532
set_option autoImplicit false
noncomputable section
namespace KWE2RhsTwo
open KWCoordinateLaplacian KWMinimumTarget KWEJoin467 KWE2499 KWE2505

theorem e2Lean_of_E2cd_r3 (hc : E2c491) (hd : E2d491) : E2Lean :=
  KWE2505.e2Lean_of_E2cd_r2 hc hd rhsTwo

theorem scalarData_of_E1cd_r3 (h1 : E1Lean) (hc : E2c491) (hd : E2d491) :
    ∃ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d ∧ ScalarData d :=
  KWE2505.scalarData_of_E1cd_r2 h1 hc hd rhsTwo

theorem rhs_coord_via_rhsTwo : LocalCH 2 (rhs coord) :=
  rhsTwo coord coefficient_smooth coord_localCH2
end KWE2RhsTwo
