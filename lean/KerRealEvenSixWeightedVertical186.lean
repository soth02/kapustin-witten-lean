import KerRealEvenSixConjugatedRows1233
import KerRealEvenSixVerticalUpgrade1161
import KerRealEvenSixElimination1231

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixWeightedVertical186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem line_pair (g : SpatialPoint → PairValue) (hg : PairSmooth g)
    (z : SpatialPoint) (hz : z ∈ spatialH) (k : Fin 2) :
    DifferentiableAt ℝ (fun t => g (Function.update z 2 t) k) (z 2) := by
  have hc := KerRealDefectCalculus1227.pair_component_smooth hg k
  have hd := (hc.contDiffAt
    (KerRealDefectCalculus1227.spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (Function.update z (2 : Fin 3)) (z 2) :=
    (contDiff_update (𝕜 := ℝ) (∞ : WithTop ℕ∞) z (2 : Fin 3)).contDiffAt.differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun q => g q k) (Function.update z 2 (z 2)) := by
    simpa only [Function.update_eq_self] using hd
  exact hd'.comp (z 2) hl

theorem polyP_vertical (d : Data) (z : SpatialPoint) (t : ℝ) :
    polyP d (Function.update z 2 t) = polyP d z := by
  simp [polyP, Function.update_noteq]

theorem polyQ_vertical (z : SpatialPoint) (t : ℝ) :
    polyQ (Function.update z 2 t) = polyQ z := by
  simp [polyQ, Function.update_noteq]

theorem weighted_vertical_zero186 (hp : PrimitiveFubini) (d : Data)
    (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0)
    (hphi : PairSmooth (phi f)) :
    KerRealEvenSixElimination1231.VerticalZero
      (KerRealEvenSixDefectSmoothness1227.weightedDefect d f) := by
  intro z hz k
  have rows := KerRealEvenSixConjugatedRows1233.conjugated_rows1233 d hs f hf hker z hz
  have hv := KerRealEvenSixVerticalUpgrade1161.phi_vertical_of_pairSmooth hp f hf hE hphi z hz
  have hv0 := congrArg (fun v : PairValue => v 0) hv
  have hv1 := congrArg (fun v : PairValue => v 1) hv
  change spatialCoordDeriv (fun q => phi f q 0) z 2 = co 2 3 f z at hv0
  change spatialCoordDeriv (fun q => phi f q 1) z 2 = co 2 2 f z at hv1
  have h0 := line_pair (phi f) hphi z hz 0
  have h1 := line_pair (phi f) hphi z hz 1
  have hw := (KerRealEvenSixConjugatedRows1233.line_potential d hs z hz).exp
  have h4 := hw.mul ((KerRealEvenSixConjugatedRows1233.line_field f hf z hz 4).const_mul (Real.sqrt 2)⁻¹)
  have h5 := hw.mul ((KerRealEvenSixConjugatedRows1233.line_field f hf z hz 5).const_mul (Real.sqrt 2)⁻¹)
  change DifferentiableAt ℝ (fun t => weight d (Function.update z 2 t) *
    ((Real.sqrt 2)⁻¹ * co 2 4 f (Function.update z 2 t))) (z 2) at h4
  change DifferentiableAt ℝ (fun t => weight d (Function.update z 2 t) *
    ((Real.sqrt 2)⁻¹ * co 2 5 f (Function.update z 2 t))) (z 2) at h5
  fin_cases k
  · change deriv (fun t => weight d (Function.update z 2 t) *
        ((Real.sqrt 2)⁻¹ * co 2 4 f (Function.update z 2 t)) +
        polyP d (Function.update z 2 t) * phi f (Function.update z 2 t) 0 -
        polyQ (Function.update z 2 t) * phi f (Function.update z 2 t) 1) (z 2) = 0
    simp only [polyP_vertical, polyQ_vertical]
    rw [deriv_sub (h4.add (h0.const_mul (polyP d z))) (h1.const_mul (polyQ z)),
      deriv_add h4 (h0.const_mul (polyP d z)), deriv_const_mul (polyP d z) h0,
      deriv_const_mul (polyQ z) h1]
    change spatialCoordDeriv (fun q => weight d q * ((Real.sqrt 2)⁻¹ * co 2 4 f q)) z 2 +
      polyP d z * spatialCoordDeriv (fun q => phi f q 0) z 2 -
      polyQ z * spatialCoordDeriv (fun q => phi f q 1) z 2 = 0
    rw [rows.2.2.1, hv0, hv1]
    ring
  · change deriv (fun t => weight d (Function.update z 2 t) *
        ((Real.sqrt 2)⁻¹ * co 2 5 f (Function.update z 2 t)) +
        polyQ (Function.update z 2 t) * phi f (Function.update z 2 t) 0 +
        polyP d (Function.update z 2 t) * phi f (Function.update z 2 t) 1) (z 2) = 0
    simp only [polyP_vertical, polyQ_vertical]
    rw [deriv_add (h5.add (h0.const_mul (polyQ z))) (h1.const_mul (polyP d z)),
      deriv_add h5 (h0.const_mul (polyQ z)), deriv_const_mul (polyQ z) h0,
      deriv_const_mul (polyP d z) h1]
    change spatialCoordDeriv (fun q => weight d q * ((Real.sqrt 2)⁻¹ * co 2 5 f q)) z 2 +
      polyQ z * spatialCoordDeriv (fun q => phi f q 0) z 2 +
      polyP d z * spatialCoordDeriv (fun q => phi f q 1) z 2 = 0
    rw [rows.2.2.2, hv0, hv1]
    ring

end KerRealEvenSixWeightedVertical186
