import SourceInclusionInjective214

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealSourceInclusionInjective214Consumer

/-- Arbitrary-argument consumer at the unchanged telescope. -/
theorem consumer214 (h : KWKerRealSourceBindCore717.IAngular)
    (hInj : KWKerRealDomain722.InclusionInjective)
    (z w : KWISpecSourceCompletion735.SourceHS735)
    (hzw : KWISpecSourceCompletion735.sourceInclusion735 z =
      KWISpecSourceCompletion735.sourceInclusion735 w) : z = w :=
  KerRealSourceInclusionInjective214.sourceInclusion735_injective214 h hInj hzw

/-- Zero-source consumer. -/
theorem consumerZero214 (h : KWKerRealSourceBindCore717.IAngular)
    (hInj : KWKerRealDomain722.InclusionInjective)
    (z : KWISpecSourceCompletion735.SourceHS735)
    (hz : KWISpecSourceCompletion735.sourceInclusion735 z = 0) : z = 0 :=
  KerRealSourceInclusionInjective214.sourceInclusion735_eq_zero214 h hInj z hz

/-- Exact-type check against the STATEMENT telescope. -/
example : (∀ (_ : KWKerRealSourceBindCore717.IAngular)
    (_ : KWKerRealDomain722.InclusionInjective),
    Function.Injective KWISpecSourceCompletion735.sourceInclusion735) :=
  KerRealSourceInclusionInjective214.sourceInclusion735_injective214

/-- Binder satisfiability: the import chain already carries an inhabitant of
InclusionInjective (KWISpecJetClosable730.inclusionInjective, imported by 735).
Its admission as a supplier is recorded at the consumer, not here. -/
theorem consumerDischarged214 (h : KWKerRealSourceBindCore717.IAngular) :
    Function.Injective KWISpecSourceCompletion735.sourceInclusion735 :=
  KerRealSourceInclusionInjective214.sourceInclusion735_injective214 h
    KWISpecJetClosable730.inclusionInjective

end KerRealSourceInclusionInjective214Consumer
