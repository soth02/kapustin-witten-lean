import Input1CoreIntegral1538
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CoreConsumer1538
theorem literal_consumer : KWKerRealRadialBind718.ISymmetryCore :=
  Input1CoreSymmetry1538.core_symmetry
theorem literal_pairing (xi eta : Core) :
    ⟪omegaL2 xi, coreL2 eta⟫_ℝ = ⟪coreL2 xi, omegaL2 eta⟫_ℝ :=
  literal_consumer xi eta
end Input1CoreConsumer1538
