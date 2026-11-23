import IBochnerPair729
import XBoundModel724

set_option autoImplicit false
noncomputable section
namespace KWIBochnerControls729
open KWKerRealDomain722 KWIBochnerPair729

/-- Positive twin at the same nonzero, genuine test pair. -/
theorem actual_identity_at_pair (hI : IBochner722) :
    qD f g = qGrad f g + qAd f g + qX f g :=
  hI KWXBoundModel724.xBound f g

/-- The universal dropped-term identity is false under the unchanged import. -/
theorem dropped_qX_refuted : IBochner722 →
    ¬ KWKerRealImports715.BochnerIntegral KWBochnerModel721.XBound
      qD qGrad qAd (fun _ _ => 0) := by
  intro hI hm
  have hi := actual_identity_at_pair hI
  have hd := hm KWXBoundModel724.xBound f g
  have hn := qX_pair_neg
  change qD f g = qGrad f g + qAd f g + 0 at hd
  linarith

/-- The universal identity with the whole X pairing sign reversed is false. -/
theorem signflip_qX_refuted : IBochner722 →
    ¬ KWKerRealImports715.BochnerIntegral KWBochnerModel721.XBound
      qD qGrad qAd (fun f g => -qX f g) := by
  intro hI hm
  have hi := actual_identity_at_pair hI
  have hd := hm KWXBoundModel724.xBound f g
  have hn := qX_pair_neg
  change qD f g = qGrad f g + qAd f g + -qX f g at hd
  linarith

end KWIBochnerControls729
