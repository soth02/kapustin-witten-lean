import KerRealLiteralPrimitiveSmoothAssembly1223
import KerRealEvenSixVerticalUpgrade1161
import KerRealEvenSixEliminationImporter1231
import KerRealEvenSixHorizontalVertical186
import KerRealEvenSixWeightedVertical186
import KerRealEvenSixHorizontalBottom186
import KerRealEvenSixWeightedBottom186

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixReconstruct186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem even6_reconstruct186
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0) :
    PairSmooth (phi f) ∧ ∀ z ∈ spatialH,
      co 2 0 f z = pairDerivative (phi f) 1 z 0 + pairDerivative (phi f) 0 z 1 ∧
      co 2 1 f z = -pairDerivative (phi f) 0 z 0 + pairDerivative (phi f) 1 z 1 ∧
      co 2 2 f z = pairDerivative (phi f) 2 z 1 ∧
      co 2 3 f z = pairDerivative (phi f) 2 z 0 ∧
      co 2 4 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyP d z*phi f z 0-polyQ z*phi f z 1) ∧
      co 2 5 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyQ z*phi f z 0+polyP d z*phi f z 1) := by
  -- P0: the first conjunct, accepted 1223
  have hphi : PairSmooth (phi f) :=
    KerRealLiteralPrimitiveSmoothAssembly1223.literal_phi_smooth1223
      hb hp hz d hd hs f hf hE hker
  -- vertical derivative of the primitive (accepted child of 1161)
  have hv := KerRealEvenSixVerticalUpgrade1161.phi_vertical_of_pairSmooth hp f hf hE hphi
  -- the four horizontal/weighted identities: guarded consumer of 1231 with P5, P6, P7, P8
  have h4 : KerRealEvenSixElimination1231.FourIdentities d f :=
    KerRealEvenSixEliminationImporter1231.guarded_consumer hz d hs f hf hphi
      (KerRealEvenSixHorizontalVertical186.horizontal_vertical_zero186 hp d hs f hf hE hker hphi)
      (KerRealEvenSixWeightedVertical186.weighted_vertical_zero186 hp d hs f hf hE hker hphi)
      (KerRealEvenSixHorizontalBottom186.horizontal_bottom_tests186 hb f hf hE hphi)
      (KerRealEvenSixWeightedBottom186.weighted_bottom_tests186 hb d hs f hf hE hphi)
  rw [KerRealEvenSixEliminationImporter1231.four_body] at h4
  refine ⟨hphi, fun z hzH => ?_⟩
  obtain ⟨e0, e1, e4, e5⟩ := h4 z hzH
  have hvz : pairDerivative (phi f) 2 z = pair (co 2 3 f z) (co 2 2 f z) := hv z hzH
  have e2 : co 2 2 f z = pairDerivative (phi f) 2 z 1 := by
    rw [hvz]; rfl
  have e3 : co 2 3 f z = pairDerivative (phi f) 2 z 0 := by
    rw [hvz]; rfl
  exact ⟨e0, e1, e2, e3, e4, e5⟩

end KerRealEvenSixReconstruct186
