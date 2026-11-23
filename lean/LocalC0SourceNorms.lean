import LocalC0CutoffBounds
import LocalC0LpSources

/-! The two actual Lp profiles used in local kernel pairing. Only their
norms and measurability are established here; support windows are separate.
Neither input field is assumed integrable or smooth outside normalizedBall. -/
set_option autoImplicit false
noncomputable section
namespace KWLocalC0SourceNorms
open KWTargetPerturbation KWA3EuclideanCoordinates KWA3HeightForcingLp
open KWA3StaticCommutator KWA3HolderRows KWA3OrdinaryPatchCutoff
open KWLocalC0Cutoff KWLocalC0LpSources MeasureTheory Set
open scoped ContDiff ENNReal

theorem forcing_profile_bound {E : Type*} [NormedAddCommGroup E]
    (chi : Point→ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (B : ℝ) (hB : 0≤B) (hb : ∀p,‖chi p‖≤B)
    (x : Point) (r : ℝ) (G : Point→E) (hG : MemLp G 6 normalizedMeasure) :
    MemLp (fun y=>‖scaledCutoff chi x r y‖*
      normalizedBall.indicator (fun z=>‖G z‖) y) 6 volume ∧
      (eLpNorm (fun y=>‖scaledCutoff chi x r y‖*
        normalizedBall.indicator (fun z=>‖G z‖) y) 6 volume).toReal≤
      B*(eLpNorm G 6 normalizedMeasure).toReal := by
  have hm : AEStronglyMeasurable (fun y=>‖scaledCutoff chi x r y‖) volume :=
    (scaled_smooth chi hc x r).continuous.norm.aestronglyMeasurable
  have hbound : ∀y∈normalizedBall,|‖scaledCutoff chi x r y‖|≤B := by
    intro y _hy
    rw [abs_of_nonneg (norm_nonneg _)]
    exact scaled_value_bound chi B hb x r y
  have h := restricted_indicator_mul normalizedBall normalizedBall_measurable 6
    (fun z=>‖G z‖) hG.norm (fun y=>‖scaledCutoff chi x r y‖) hm B hB hbound
  simpa only [normalizedMeasure,eLpNorm_norm] using h

theorem commutator_profile_bound
    (chi : Point→ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (J : ℝ) (hJ : 0≤J) (hj : ∀p,‖cutoffGradient chi p‖≤J)
    (x : Point) (r : ℝ) (hr : 0<r) (U : Correction)
    (hU : MemLp (fun y=>euclideanState (correctionValue U y)) 4 normalizedMeasure) :
    MemLp (fun y=>‖boundedCommutator‖*‖cutoffGradient (scaledCutoff chi x r) y‖*
      normalizedBall.indicator (fun z=>‖euclideanState (correctionValue U z)‖) y) 4 volume ∧
      (eLpNorm (fun y=>‖boundedCommutator‖*‖cutoffGradient (scaledCutoff chi x r) y‖*
        normalizedBall.indicator (fun z=>‖euclideanState (correctionValue U z)‖) y) 4 volume).toReal≤
      (‖boundedCommutator‖*J/r)*
        (eLpNorm (fun y=>euclideanState (correctionValue U y)) 4 normalizedMeasure).toReal := by
  have hgrad := cutoff_gradient_smooth (scaledCutoff chi x r) (scaled_smooth chi hc x r)
  have hm : AEStronglyMeasurable
      (fun y=>‖boundedCommutator‖*‖cutoffGradient (scaledCutoff chi x r) y‖) volume :=
    (continuous_const.mul hgrad.continuous.norm).aestronglyMeasurable
  have hB : 0≤‖boundedCommutator‖*J/r := by positivity
  have hbound : ∀y∈normalizedBall,
      |‖boundedCommutator‖*‖cutoffGradient (scaledCutoff chi x r) y‖|≤
        ‖boundedCommutator‖*J/r := by
    intro y _hy
    have hz : 0≤‖boundedCommutator‖*‖cutoffGradient (scaledCutoff chi x r) y‖ := by positivity
    rw [abs_of_nonneg hz]
    calc
      _ ≤ ‖boundedCommutator‖*(J/r) := mul_le_mul_of_nonneg_left
        (scaled_gradient_bound chi hc J hJ hj x r hr y) (norm_nonneg boundedCommutator)
      _ = _ := by ring
  have h := restricted_indicator_mul normalizedBall normalizedBall_measurable 4
    (fun z=>‖euclideanState (correctionValue U z)‖) hU.norm
    (fun y=>‖boundedCommutator‖*‖cutoffGradient (scaledCutoff chi x r) y‖) hm
    (‖boundedCommutator‖*J/r) hB hbound
  simpa only [normalizedMeasure,eLpNorm_norm] using h

end KWLocalC0SourceNorms
