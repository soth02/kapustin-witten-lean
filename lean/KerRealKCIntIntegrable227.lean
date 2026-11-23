import KerRealKCIntHeight227
import KerRealKCIntTonelli227
import StrandCutoff

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntIntegrable227
open MeasureTheory
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open scoped ENNReal ContDiff

theorem kc_weighted_integrable227 (d : Data) (ha : 0 < d.a) (M : ℝ)
    (weight : SpatialPoint → ℝ) (hW : WeightBound d.a M weight)
    (hwc : ContinuousOn weight spatialH)
    (b c m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (hbL : MemLp (heightDivide 1 b) 2 spatialMeasure)
    (hcL : MemLp (heightDivide 1 c) 2 spatialMeasure)
    (hoff : ∀ z ∈ spatialH, (polyP d z) ^ 2 + (polyQ z) ^ 2 ≠ 0 →
      m z = muQuotient d b z)
    (hhor : ∀ z ∈ spatialH,
      pairDerivative m 1 z 0 - pairDerivative m 0 z 1 = (weight z)⁻¹ * c z 0 ∧
      pairDerivative m 0 z 0 + pairDerivative m 1 z 1 = (weight z)⁻¹ * c z 1) :
    Integrable (fun z => ‖weight z • m z‖ ^ 2 / (z 2) ^ 4) spatialMeasure := by
  obtain ⟨η, L, hη, h1, h0, hrange, hd0, hL0, hd⟩ :=
    KerRealStrandCutoff216.strand_cutoff_exists216
  let A : ℝ≥0∞ := ENNReal.ofReal (1600 * (Real.exp (2 * M) * 202) ^ 4)
  let B : ℝ≥0∞ := ENNReal.ofReal
    (128 * (Real.exp (2 * M) * 202) ^ 4 * L ^ 2 * Real.exp (2 * M) + 2 * Real.exp (2 * M))
  let f : SpatialPoint → ℝ := fun z => ‖weight z • m z‖ ^ 2 / (z 2) ^ 4
  let C : SpatialPoint → ℝ≥0∞ := fun z => ENNReal.ofReal (‖heightDivide 1 c z‖ ^ 2)
  let D : SpatialPoint → ℝ≥0∞ := fun z => ENNReal.ofReal (‖heightDivide 1 b z‖ ^ 2)
  have hS : MeasurableSet spatialH := measurableSet_lt continuous_const.measurable
    (continuous_apply 2).measurable
  have hfc : ContinuousOn f spatialH :=
    (hwc.smul hm.continuousOn).norm.pow 2 |>.div
      ((continuous_apply 2).continuousOn.pow 4) (fun z hz => pow_ne_zero _ (ne_of_gt hz))
  have hfm : AEStronglyMeasurable f spatialMeasure := hfc.aestronglyMeasurable hS
  have hCi : Integrable (fun z => ‖heightDivide 1 c z‖ ^ 2) spatialMeasure :=
    hcL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hDi : Integrable (fun z => ‖heightDivide 1 b z‖ ^ 2) spatialMeasure :=
    hbL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hCm : AEMeasurable C spatialMeasure := hCi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hDm : AEMeasurable D spatialMeasure := hDi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hGm : AEMeasurable (fun z => A * C z + B * D z) spatialMeasure :=
    (aemeasurable_const.mul hCm).add (aemeasurable_const.mul hDm)
  have bound : (∫⁻ z, ENNReal.ofReal (f z) ∂spatialMeasure) ≤
      ∫⁻ z, A * C z + B * D z ∂spatialMeasure := by
    rw [KerRealKCIntTonelli227.spatial_lintegral_slices227 _ hfm.aemeasurable.ennreal_ofReal,
      KerRealKCIntTonelli227.spatial_lintegral_slices227 _ hGm]
    apply setLIntegral_mono' measurableSet_Ioi
    intro y hy
    have hh := KerRealKCIntHeight227.kci_height227 η L hη h1 h0 hrange hd0
      (fun t => (hd t).2) d ha M weight hW hwc b c m hm hoff hhor y hy
    have hh' : (∫⁻ ζ : ℂ, ENNReal.ofReal (f ![ζ.re, ζ.im, y])) ≤
        A * (∫⁻ ζ : ℂ, C ![ζ.re, ζ.im, y]) + B * (∫⁻ ζ : ℂ, D ![ζ.re, ζ.im, y]) := by
      simpa [f, C, D, A, B] using hh
    refine hh'.trans ?_
    rw [← lintegral_const_mul' _ _ (show A ≠ (⊤ : ℝ≥0∞) from ENNReal.ofReal_ne_top),
      ← lintegral_const_mul' _ _ (show B ≠ (⊤ : ℝ≥0∞) from ENNReal.ofReal_ne_top)]
    exact le_lintegral_add _ _
  have finite : (∫⁻ z, A * C z + B * D z ∂spatialMeasure) < (⊤ : ℝ≥0∞) := by
    rw [lintegral_add_left' (aemeasurable_const.mul hCm),
      lintegral_const_mul' _ _ (show A ≠ (⊤ : ℝ≥0∞) from ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ (show B ≠ (⊤ : ℝ≥0∞) from ENNReal.ofReal_ne_top)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCi.lintegral_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDi.lintegral_lt_top⟩
  exact ⟨hfm, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (fun z => div_nonneg (sq_nonneg _) (by positivity)))).2 (bound.trans_lt finite)⟩

end KerRealKCIntIntegrable227
