import ISpecSourceCompletion735
set_option autoImplicit false
namespace Input1SourceFixedTestPairing009
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735
open scoped RealInnerProductSpace
theorem source_fixed_test_pairing
    (hA : IAngular) (hSym : ISymmetryCore)
    (z : SourceHS735) (eta : Core) :
    ⟪sourceOmega735 z, coreL2 eta⟫ =
      ⟪sourceInclusion735 z, omegaL2 eta⟫ := by
  rw [sourceOmega_commutes hA, sourceInclusion_commutes hA,
    KWKerRealISpecOmegaExtend726.Omega2_eq_extension hA]
  refine KWKerRealISpecHilbert722.coreEmbed_dense.induction_on (sourceEquiv hA z)
    (isClosed_eq
      ((KWKerRealISpecOmegaExtend726.omegaExtension hA).continuous.inner continuous_const)
      (KWKerRealDomain722.iS.continuous.inner continuous_const)) ?_
  intro xi
  rw [KWKerRealISpecOmegaExtend726.omegaExtension_core,
    KWKerRealISpecHilbert722.iS_coreEmbed]
  exact hSym xi eta
theorem source_eigen_fixed_test
    (hA : IAngular) (hSym : ISymmetryCore)
    (z : SourceHS735) (lam : ℝ)
    (hz : sourceOmega735 z = lam • sourceInclusion735 z)
    (eta : Core) :
    ⟪sourceInclusion735 z, omegaL2 eta⟫ =
      lam * ⟪sourceInclusion735 z, coreL2 eta⟫ := by
  rw [← source_fixed_test_pairing hA hSym z eta, hz, real_inner_smul_left]
end Input1SourceFixedTestPairing009
