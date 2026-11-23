import Gain505
import Controls505
set_option autoImplicit false
noncomputable section
namespace KWE2505
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff

theorem coord_localCH2 : LocalCH 2 coord := smooth_localCH coord_smooth.contDiffOn 2

theorem rhs_coord_localCH2 : LocalCH 2 (rhs coord) := by
  apply smooth_localCH _ 2
  exact coefficient_smooth.neg.mul ((contDiffOn_const.mul coord_smooth.contDiffOn).exp)

theorem clause2_order2_nonvac :
    (coord ((0:ℝ),0,1) ≠ coord ((1:ℝ),0,1)) ∧ LocalCH 2 coord ∧ LocalCH 2 (rhs coord) :=
  ⟨coord_nonconstant,coord_localCH2,rhs_coord_localCH2⟩
end KWE2505
