import Linear637R277
import Domain612R277
import Hx554R277
import Join345R277
set_option autoImplicit false
noncomputable section
namespace KWHx644
open KWHx612 KWSzaHtail258 KWSeamm280

noncomputable def testEquiv : testSpace ≃ₗ[ℂ] physicalDomain :=
  LinearEquiv.ofInjective qLinear qLinear_injective

noncomputable def T_d (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    Carrier muX →ₗ.[ℂ] Carrier muX where
  domain := physicalDomain
  toFun := (KWHx637.T_d d hs).comp testEquiv.symm.toLinearMap

theorem T_d_domain (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    (T_d d hs).domain = physicalDomain := rfl

theorem testEquiv_val (v : testSpace) : (testEquiv v : Carrier muX) = qLinear v := rfl

theorem T_d_apply (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (v : testSpace) : T_d d hs (testEquiv v) = KWHx637.T_d d hs v := by
  change KWHx637.T_d d hs (testEquiv.symm (testEquiv v)) = _
  rw [testEquiv.symm_apply_apply]

theorem T_d_rep (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (v : testSpace) :
    (T_d d hs (testEquiv v) : X3 → CValue) =ᵐ[muX] KWHx608.action603 d v := by
  rw [T_d_apply]
  exact KWHx637.actionLpUncond_rep d hs v

theorem zero_mem_domain (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    (0 : Carrier muX) ∈ (T_d d hs).domain := (T_d d hs).domain.zero_mem

theorem T_d_zero (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    T_d d hs 0 = 0 := (T_d d hs).map_zero

end KWHx644
