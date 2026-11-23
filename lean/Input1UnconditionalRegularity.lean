import Input1ReconstructLocalizedField
import Input1RegularityGlue
import Input1FourierMomentWeights
import Input1RegularityRapidDecay

set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory
namespace Input1Unconditional

/-- The rank-uniform interior regularity assertion in import 759, with its
original ellipticity, local square integrability and weak equation. -/
theorem interior_regularity : KerRealA1InteriorRegularityImport759.InteriorRegularity := by
  intro m A hA V hV f hL hWeak
  apply Input1FourierReconstruction.of_localizations
  intro χ hχ hc hs
  have ht : Input1RegularityFourier.Test χ := ⟨hχ,hc,hs⟩
  have hdec := fun k => Input1RegularityFourier.rapid A hA hV hL hWeak k χ ht
  obtain ⟨v,hv,hae⟩ := Input1FourierReconstruction.reconstruct (fun z => χ z • f z)
    (fun i => Input1FourierMomentWeights.weighted f χ hL hχ.continuous hc hs hdec i)
  exact ⟨v,hv,ae_restrict_of_ae hae⟩

end Input1Unconditional
