import ISpecSourceCompletion735

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealSourceInclusionInjective214

/-- Target (STATEMENT.lean telescope, verbatim). -/
theorem sourceInclusion735_injective214 (h : KWKerRealSourceBindCore717.IAngular)
    (hInj : KWKerRealDomain722.InclusionInjective) :
    Function.Injective KWISpecSourceCompletion735.sourceInclusion735 := by
  intro z w hzw
  have hI : Function.Injective KWKerRealDomain722.iS := hInj
  rw [KWISpecSourceCompletion735.sourceInclusion_commutes h z,
    KWISpecSourceCompletion735.sourceInclusion_commutes h w] at hzw
  exact (KWISpecSourceCompletion735.sourceEquiv h).injective (hI hzw)

/-- The selector vanishes at the zero source element under IAngular. -/
theorem sourceInclusion735_zero214 (h : KWKerRealSourceBindCore717.IAngular) :
    KWISpecSourceCompletion735.sourceInclusion735 0 = 0 := by
  rw [KWISpecSourceCompletion735.sourceInclusion_commutes h 0, map_zero, map_zero]

/-- Zero-source specialization (the hS consumer shape). -/
theorem sourceInclusion735_eq_zero214 (h : KWKerRealSourceBindCore717.IAngular)
    (hInj : KWKerRealDomain722.InclusionInjective)
    (z : KWISpecSourceCompletion735.SourceHS735)
    (hz : KWISpecSourceCompletion735.sourceInclusion735 z = 0) : z = 0 :=
  sourceInclusion735_injective214 h hInj (hz.trans (sourceInclusion735_zero214 h).symm)

end KerRealSourceInclusionInjective214
