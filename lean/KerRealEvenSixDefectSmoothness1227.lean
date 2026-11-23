import KerRealDefectCalculus1227

/- WRITTEN SPECIFICATION ONLY. Not compiled, imported, or offered as a theorem.
   Intended future module: KerRealRemainingReconstruction1224.
   Defining Props avoids introducing sorry, an axiom, or an assumed reconstruction.
   The public target's hphi is the explicitly supplied future premise. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixDefectSmoothness1227
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

noncomputable def horizontalDefect (f : Field) (z : SpatialPoint) : PairValue :=
  pair (co 2 0 f z - (pairDerivative (phi f) 1 z 0 + pairDerivative (phi f) 0 z 1))
    (co 2 1 f z - (-pairDerivative (phi f) 0 z 0 + pairDerivative (phi f) 1 z 1))

noncomputable def weightedDefect (d : Data) (f : Field) (z : SpatialPoint) : PairValue :=
  pair (weight d z * ((Real.sqrt 2)⁻¹ * co 2 4 f z) +
      polyP d z * phi f z 0 - polyQ z * phi f z 1)
    (weight d z * ((Real.sqrt 2)⁻¹ * co 2 5 f z) +
      polyQ z * phi f z 0 + polyP d z * phi f z 1)

def DefectSmoothness1224 : Prop :=
  ∀ (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (hphi : PairSmooth (phi f)),
    PairSmooth (horizontalDefect f) ∧ PairSmooth (weightedDefect d f)

open KerRealDefectCalculus1227

theorem defect_smoothness1227 : DefectSmoothness1224 := by
  intro d hs f hf hphi
  have hc := co_smooth hf
  have hp := pair_component_smooth hphi
  have hd := pair_derivative_component_smooth hphi
  constructor
  · exact pair_smooth ((hc 2 0).sub ((hd 1 0).add (hd 0 1)))
      ((hc 2 1).sub ((hd 0 0).neg.add (hd 1 1)))
  · have hw := weight_smooth d hs.1
    have hP := polyP_smooth d
    have hQ := polyQ_smooth
    exact pair_smooth
      (((hw.mul (contDiffOn_const.mul (hc 2 4))).add (hP.mul (hp 0))).sub
        (hQ.mul (hp 1)))
      (((hw.mul (contDiffOn_const.mul (hc 2 5))).add (hQ.mul (hp 0))).add
        (hP.mul (hp 1)))

end KerRealEvenSixDefectSmoothness1227
