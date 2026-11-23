import ISpecJetClosable730
import ISpecOmegaExtend726
import ISpecSourceCompletion735

set_option autoImplicit false
noncomputable section
namespace KWISpecSourceBind735
open KWKerRealDomain722
open KWKerRealSourceBindCore717 KWISpecSourceCompletion735

/-- Spectral transport only: the two commuting equations and the linear
homeomorphism identify the actual eigenvector equations, including both ends
of the closed interval. No spectral fact is assumed by this theorem. -/
theorem noEigenvalues_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] HS) (iE OmE : E → LS) (OmH : HS → LS)
    (hi : ∀ z, iE z = iS (e z))
    (hOm : ∀ z, OmE z = OmH (e z)) :
    KWKerRealImports715.NoEigenvalues iE OmE ↔
      KWKerRealImports715.NoEigenvalues (fun z : HS => iS z) OmH := by
  constructor
  · intro h lam hl hu z hz
    have heq : OmE (e.symm z) = lam • iE (e.symm z) := by
      simpa only [hi, hOm, e.apply_symm_apply] using hz
    have hzero := h lam hl hu (e.symm z) heq
    simpa only [e.apply_symm_apply, map_zero] using congrArg e hzero
  · intro h lam hl hu z hz
    have heq : OmH (e z) = lam • iS (e z) := by
      simpa only [hi, hOm] using hz
    have hzero := h lam hl hu (e z) heq
    exact e.injective (hzero.trans (map_zero e).symm)

theorem spectral_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] HS) (iE OmE : E → LS)
    (hi : ∀ z, iE z = iS (e z))
    (hOm : ∀ z, OmE z = Omega2 (e z)) :
    KWKerRealImports715.NoEigenvalues iE OmE ↔ ISpec722 :=
  noEigenvalues_transport e iE OmE Omega2 hi hOm

/-- Taubes II.5.1 at the energy-only source completion. This is an import
proposition, not an axiom or a proof of the imported assertion. -/
noncomputable def SourceISpec735 : Prop :=
  KWKerRealImports715.NoEigenvalues sourceInclusion735 sourceOmega735

theorem sourceISpec_iff_ispec722 (hA : IAngular) : SourceISpec735 ↔ ISpec722 :=
  spectral_transport (sourceEquiv hA) sourceInclusion735 sourceOmega735
    (sourceInclusion_commutes hA) (sourceOmega_commutes hA)

theorem ispec722_of_imports (hA : IAngular) (hS : SourceISpec735) : ISpec722 :=
  (sourceISpec_iff_ispec722 hA).mp hS

theorem sourceISpec_of_ispec722 (hA : IAngular) : ISpec722 → SourceISpec735 :=
  (sourceISpec_iff_ispec722 hA).mpr

end KWISpecSourceBind735
