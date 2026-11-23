import KerRealConjugatedPrimitiveSubharmonic1153
import KerRealWeightedHalfspaceVanishing1168
import KerRealLiteralReconstruction1106
import KerRealOddFourCurrent902

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealOddFourLiouvilleApplication1222
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation KWMinimumTarget MeasureTheory
open KerRealSubharmonicCalculus1153 KerRealOddFourCurrent902
open scoped ContDiff ENNReal

/-- The scalar theorem is applied to this very field and background. Reconstruction
uses the two signed horizontal sum/curl equations and both vertical components. -/
theorem odd4_zero_on_halfspace_of_weighted_primitive1222
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (hInt : Integrable
      (fun z : SpatialPoint => ‖(weight d z)⁻¹ • psi d f z‖^2 / (z 2)^4)
      spatialMeasure) :
    ∀ z ∈ spatialH, proj 3 f z = 0 := by
  have hsub := KerRealConjugatedPrimitiveSubharmonic1140.conjugated_primitive_norm_sq_subharmonic1140
    hb hp hz d hd hs f hf hE hker
  have hzero := KerRealWeightedHalfspaceVanishing1168.scalar_weighted_halfspace_liouville1140
    (fun z => ‖(weight d z)⁻¹ • psi d f z‖^2) hsub.1 hsub.2.1 hsub.2.2 hInt
  have hq : ∀ k : Fin 2, ∀ z ∈ spatialH, q d f k z = 0 := by
    intro k z hmem
    have hv : (weight d z)⁻¹ • psi d f z = 0 := by
      apply norm_eq_zero.mp
      exact (pow_eq_zero (hzero z hmem))
    exact congrArg (fun v : PairValue => v k) hv
  have hD : ∀ (i : Fin 3) (k : Fin 2) (z : SpatialPoint), z ∈ spatialH →
      D i (q d f k) z = 0 := by
    intro i k z hmem
    rw [D_congr _ (fun _ => 0) (hq k) i z hmem]
    simp only [D, fderiv_const, ContinuousLinearMap.zero_apply]
    rfl
  have hr := reconstruction_q1153 hb hp hz d hd hs f hf hE hker
  intro z hmem
  have hc := hr.2 z hmem
  have hc0 : co 3 0 f z = 0 := by
    simpa only [hD 0 0 z hmem, hD 1 1 z hmem, hq 0 z hmem, hq 1 z hmem,
      mul_zero, add_zero] using hc.1
  have hc1 : co 3 1 f z = 0 := by
    simpa only [hD 1 0 z hmem, hD 0 1 z hmem, hq 0 z hmem, hq 1 z hmem,
      mul_zero, add_zero, sub_self] using hc.2.1
  have hc2 : co 3 2 f z = 0 := by
    simpa only [hD 2 0 z hmem, hq 0 z hmem, mul_zero, add_zero] using hc.2.2.1
  have hc3 : co 3 3 f z = 0 := by
    simpa only [hD 2 1 z hmem, hq 1 z hmem, mul_zero, add_zero, neg_zero] using hc.2.2.2
  apply norm_eq_zero.mp
  apply pow_eq_zero
  rw [proj3_norm_sq, hc0, hc1, hc2, hc3]
  norm_num

theorem odd4_zero_of_weighted_primitive1222
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (hInt : Integrable
      (fun z : SpatialPoint => ‖(weight d z)⁻¹ • psi d f z‖^2 / (z 2)^4)
      spatialMeasure) :
    proj 3 f =ᵐ[spatialMeasure] 0 := by
  have hpoint := odd4_zero_on_halfspace_of_weighted_primitive1222
    hb hp hz d hd hs f hf hE hker hInt
  exact (ae_restrict_mem spatialH_open.measurableSet).mono hpoint

end KerRealOddFourLiouvilleApplication1222
