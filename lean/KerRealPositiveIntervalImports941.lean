import ISpecSourceBind735

set_option autoImplicit false
noncomputable section
namespace KerRealPositiveIntervalImports941
open KWKerRealDomain722 KWKerRealSourceBindCore717 KWISpecSourceCompletion735
universe u v

/-- Corrected project interval only; its truth at the source is unproved here. -/
noncomputable def NoEigenvaluesPositive941
    {H : Type u} {L : Type v} [Zero H] [AddCommGroup L] [Module ℝ L]
    (inclusion omega : H → L) : Prop :=
  ∀ (lam : ℝ), (1 / 2 : ℝ) ≤ lam → lam ≤ (3 / 2 : ℝ) →
    ∀ xi : H, omega xi = lam • inclusion xi → xi = 0

noncomputable def ISpecPositive941 : Prop :=
  NoEigenvaluesPositive941 (fun z : HS => iS z) Omega2

noncomputable def SourceISpecPositive941 : Prop :=
  NoEigenvaluesPositive941 sourceInclusion735 sourceOmega735

theorem noEigenvalues_positive_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] HS) (iE OmE : E → LS) (OmH : HS → LS)
    (hi : ∀ z, iE z = iS (e z))
    (hOm : ∀ z, OmE z = OmH (e z)) :
    NoEigenvaluesPositive941 iE OmE ↔
      NoEigenvaluesPositive941 (fun z : HS => iS z) OmH := by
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

theorem sourceISpecPositive_iff_ispecPositive (hA : IAngular) :
    SourceISpecPositive941 ↔ ISpecPositive941 :=
  noEigenvalues_positive_transport (sourceEquiv hA) sourceInclusion735 sourceOmega735
    Omega2 (sourceInclusion_commutes hA) (sourceOmega_commutes hA)

theorem ispecPositive_of_imports (hA : IAngular) (hS : SourceISpecPositive941) :
    ISpecPositive941 :=
  (sourceISpecPositive_iff_ispecPositive hA).mp hS

theorem sourceISpecPositive_of_ispecPositive (hA : IAngular) :
    ISpecPositive941 → SourceISpecPositive941 :=
  (sourceISpecPositive_iff_ispecPositive hA).mpr

theorem spectral_import_seam (hA : IAngular) (hS : SourceISpecPositive941) :
    ISpecPositive941 :=
  ispecPositive_of_imports hA hS

end KerRealPositiveIntervalImports941
