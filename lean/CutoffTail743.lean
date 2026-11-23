import AnalyticShapes713
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The measure-theoretic leaf of A4. This does not construct the cutoffs. -/
set_option autoImplicit false
noncomputable section
namespace KerRealSeamA1A4743
open KWA3StaticSlices KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- The original completion already supplies the integrable Hardy density. -/
theorem hardy_density_integrable (X : E3) :
    Integrable (fun z => ‖hardyPart (X : SliceJetL2) z‖ ^ 2) spatialMeasure :=
  (Lp.memLp (hardyPart (X : SliceJetL2))).norm.integrable_sq

/-- A bounded scalar multiplier tending to zero has vanishing Hardy-weighted
integral. No kernel equation, smooth representative, or unweighted L² is used. -/
theorem hardy_multiplier_tendsto (X : E3) (a : ℕ → SpatialPoint → ℝ)
    (M : ℝ)
    (ha : ∀ n, AEStronglyMeasurable (a n) spatialMeasure)
    (hb : ∀ n, ∀ᵐ z ∂spatialMeasure, |a n z| ≤ M)
    (hl : ∀ᵐ z ∂spatialMeasure, Tendsto (fun n => a n z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, a n z * ‖hardyPart (X : SliceJetL2) z‖ ^ 2
      ∂spatialMeasure) atTop (𝓝 0) := by
  have hi := hardy_density_integrable X
  have hm := hi.aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun z => M * ‖hardyPart (X : SliceJetL2) z‖ ^ 2)
    (fun n => (ha n).mul hm) (hi.const_mul M) ?_ ?_
  · simpa using h
  · intro n
    filter_upwards [hb n] with z hz
    simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_pow, abs_norm] using
      mul_le_mul_of_nonneg_right hz (sq_nonneg ‖hardyPart (X : SliceJetL2) z‖)
  · filter_upwards [hl] with z hz
    simpa using hz.mul_const (‖hardyPart (X : SliceJetL2) z‖ ^ 2)

/-- The multiplier in A4, with the height absorbed into its derivatives. -/
noncomputable def cutoffMultiplier (η : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  (∑ j : Fin 3, (spatialCoordDeriv η z j)^2) * (z 2)^2

theorem cutoff_integrand_eq (X : E3) (η : SpatialPoint → ℝ) (z : SpatialPoint) :
    (∑ j : Fin 3, (spatialCoordDeriv η z j)^2) * ‖realize X z‖^2 =
      cutoffMultiplier η z * ‖hardyPart (X : SliceJetL2) z‖^2 := by
  simp only [realize, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    cutoffMultiplier]
  ring

/-- The remaining analytic step for A4 is a uniformly bounded, a.e. vanishing
height-weighted gradient multiplier, not an extra field-regularity premise. -/
theorem cutoff_error_tendsto (X : E3) (η : ℕ → SpatialPoint → ℝ)
    (M : ℝ)
    (ha : ∀ n, AEStronglyMeasurable (cutoffMultiplier (η n)) spatialMeasure)
    (hb : ∀ n, ∀ᵐ z ∂spatialMeasure, |cutoffMultiplier (η n) z| ≤ M)
    (hl : ∀ᵐ z ∂spatialMeasure,
      Tendsto (fun n => cutoffMultiplier (η n) z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z,
      (∑ j : Fin 3, (spatialCoordDeriv (η n) z j)^2) * ‖realize X z‖^2
      ∂spatialMeasure) atTop (𝓝 0) := by
  simpa only [cutoff_integrand_eq] using hardy_multiplier_tendsto X
    (fun n => cutoffMultiplier (η n)) M ha hb hl

end KerRealSeamA1A4743
