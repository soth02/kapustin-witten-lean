import A3UniformPhysicalL4
import A3HeightWeightAbsorption
import BoundaryConclusions
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
namespace KWA3EndTail
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWMinimumTarget KWTargetBoundary KWA3PhysicalWeakField KWA3EuclideanCoordinates
open KWA3UniformPhysicalL4 KWA3HeightWeightAbsorption MeasureTheory Set Filter
open scoped ENNReal Topology

def exterior (R : ℝ) : Set Point := {p | R < radius p}

def tailL4 (f : Point → EuclideanState) (R : ℝ) : ℝ≥0∞ :=
  eLpNorm f 4 (halfSpaceMeasure.restrict (exterior R))

theorem exterior_measurable (R : ℝ) : MeasurableSet (exterior R) := by
  apply (isOpen_lt continuous_const ?_).measurableSet
  unfold radius
  fun_prop

theorem tailL4_congr_ae (f g : Point → EuclideanState)
    (he : f =ᵐ[halfSpaceMeasure] g) (R : ℝ) : tailL4 f R = tailL4 g R :=
  eLpNorm_congr_ae (ae_restrict_of_ae he)

theorem tailL4_le_global (f : Point → EuclideanState) (R : ℝ) :
    tailL4 f R ≤ eLpNorm f 4 halfSpaceMeasure :=
  eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The full four-dimensional Euclidean tail of an actual L4 field vanishes.
This is measure convergence, with no PDE or pointwise assertion. -/
theorem finite_tail_tendsto_zero (f : Point → EuclideanState)
    (hf : MemLp f 4 halfSpaceMeasure) :
    Tendsto (tailL4 f) atTop (𝓝 0) := by
  let g := hf.1.mk f
  have hg : StronglyMeasurable g := hf.1.stronglyMeasurable_mk
  have he : f =ᵐ[halfSpaceMeasure] g := hf.1.ae_eq_mk
  have hgf : eLpNorm g 4 halfSpaceMeasure < ⊤ := by
    rw [← eLpNorm_congr_ae he]
    exact hf.2
  let b : Point → ℝ≥0∞ := fun p => ‖g p‖ₑ ^ (4 : ℝ)
  have hb : Measurable b := hg.measurable.enorm.pow_const _
  have hfinite : (∫⁻ p, b p ∂halfSpaceMeasure) ≠ ⊤ := by
    exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) hgf).ne
  have hlim : Tendsto (fun R : ℝ => ∫⁻ p, (exterior R).indicator b p ∂halfSpaceMeasure)
      atTop (𝓝 0) := by
    have hh := tendsto_lintegral_filter_of_dominated_convergence (l := (atTop : Filter ℝ)) b
      (Filter.Eventually.of_forall (fun R : ℝ => hb.indicator (exterior_measurable R)))
      (Filter.Eventually.of_forall (fun R : ℝ => Filter.Eventually.of_forall
        (fun p : Point => show (exterior R).indicator b p ≤ b p from by
          by_cases h : p ∈ exterior R <;> simp [h]))) hfinite
      (f := fun _ : Point => (0 : ℝ≥0∞)) ?_
    · simpa using hh
    · apply Filter.Eventually.of_forall
      intro p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (radius p)] with R hR
      simp [exterior,not_lt.mpr hR]
  have hp := (show Continuous (fun x : ℝ≥0∞ => x ^ (1/4 : ℝ)) from
    ENNReal.continuous_rpow_const).continuousAt.tendsto.comp hlim
  have heq (R : ℝ) : tailL4 f R =
      (∫⁻ p, (exterior R).indicator b p ∂halfSpaceMeasure) ^ (1/4 : ℝ) := by
    rw [tailL4_congr_ae f g he]
    unfold tailL4
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)]
    simp only [ENNReal.toReal_ofNat]
    rw [lintegral_indicator (exterior_measurable R)]
  simpa only [Function.comp_def,← heq,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/4)] using hp

end KWA3EndTail
