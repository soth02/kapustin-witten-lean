import KerRealHorizontalPointwise1102
import KerRealVerticalPrimitive1010
import KerRealLiteralPrimitiveSmooth1100
import KerRealDefectVerticalConstancy1014
import KerRealOddFourCurrentConsumer902
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealLiteralReconstruction1106

theorem odd4_reconstruct796
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    PairSmooth (psi d f) ∧ ∀ z ∈ spatialH,
      pairDerivative (psi d f) 2 z = weight d z • pair (co 3 2 f z) (-co 3 3 f z) ∧
      pairDerivative (psi d f) 0 z 0 + pairDerivative (psi d f) 1 z 1 = weight d z*co 3 0 f z ∧
      pairDerivative (psi d f) 1 z 0 - pairDerivative (psi d f) 0 z 1 = weight d z*co 3 1 f z :=
  ⟨KerRealLiteralPrimitiveSmooth1100.literal_pair_smooth908 d hs f hf hE hker,
    fun z hmem =>
      ⟨KerRealVerticalPrimitive1010.vertical_ftc908 d hs f hf hE hker z hmem,
        KerRealHorizontalPointwise1102.horizontal_pointwise908 d hs f hf hE hker z hmem⟩⟩

theorem current_of_reconstruction1106
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (j4 d f) spatialH ∧
      ∀ z ∈ spatialH, divergence (j4 d f) z = density 3 f z ∧
        ‖j4 d f z‖ ≤ ‖(weight d z)⁻¹ • psi d f z‖ * ‖proj 3 f z‖ :=
  let hrec := odd4_reconstruct796 hb hp hz d hd hs f hf hE hker
  KerRealOddFourCurrent902.odd4_current796 d f hf
    hrec.1
    (fun z hmem => (hrec.2 z hmem).1)
    (fun z hmem => (hrec.2 z hmem).2)
    hker
    (KerRealDefectVerticalConstancy1014.weight_contDiffOn1014 d hs)

end KerRealLiteralReconstruction1106
