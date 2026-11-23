import IBochnerControls729

set_option autoImplicit false
noncomputable section
namespace KWKerRealIBochnerBind729
open KWKerRealDomain722

/-- The unchanged literature import, with its X-bound antecedent discharged.
This is not a kernel proof of the imported integration-by-parts identity. -/
theorem ibochner_identity (hI : KWKerRealDomain722.IBochner722)
    (f g : BochnerTest) : qD f g = qGrad f g + qAd f g + qX f g :=
  hI KWXBoundModel724.xBound f g

end KWKerRealIBochnerBind729
