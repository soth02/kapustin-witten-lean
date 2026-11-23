import KerRealWeightedBallTail1162
import KerRealHeightTail1157
import KerRealLinearFloorTrace1157

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealScalarBallMeanTrace1140
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open MeasureTheory Filter Set
open scoped ContDiff Topology

/-- Nonnegativity is used only on the support of the original restricted measure. -/
theorem weighted_nonneg_ae (h : SpatialPoint → ℝ)
    (hn : ∀ z ∈ spatialH, 0 ≤ h z) :
    0 ≤ᵐ[spatialMeasure] (fun z : SpatialPoint => h z / (z 2)^4) := by
  have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  filter_upwards [hH] with z hz
  exact div_nonneg (hn z hz) (pow_nonneg (le_of_lt hz) 4)

/-- A genuine L1 bound; no inference from the totalized value of an integral. -/
theorem weighted_tail_le_total (h : SpatialPoint → ℝ)
    (hn : ∀ z ∈ spatialH, 0 ≤ h z)
    (hi : Integrable (fun z : SpatialPoint => h z / (z 2)^4) spatialMeasure)
    (a : ℝ) :
    (∫ w in {w : SpatialPoint | a ≤ w 2}, h w / (w 2)^4 ∂spatialMeasure) ≤
      ∫ w : SpatialPoint, h w / (w 2)^4 ∂spatialMeasure :=
  setIntegral_le_integral hi (weighted_nonneg_ae h hn)

theorem subharmonic_linear_tail_and_floor_trace1140
    (h : SpatialPoint → ℝ)
    (h_smooth : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h spatialH)
    (h_nonneg : ∀ z ∈ spatialH, 0 ≤ h z)
    (h_subharm : ∀ z ∈ spatialH,
      0 ≤ KWCoordinateLaplacian.laplacian (fun p => h ![p.1, p.2.1, p.2.2]) (z 0, z 1, z 2))
    (h_int : Integrable (fun z : SpatialPoint => h z / (z 2)^4) spatialMeasure) :
    (∀ z ∈ spatialH,
      h z ≤ (243 / (8 * Real.pi)) * (z 2) *
        ∫ w in {w : SpatialPoint | z 2 / 2 ≤ w 2}, (h w / (w 2)^4) ∂spatialMeasure) ∧
    Tendsto
      (fun a : ℝ => ∫ w in {w : SpatialPoint | a ≤ w 2}, (h w / (w 2)^4) ∂spatialMeasure)
      atTop (nhds 0) ∧
    ∃ h_ext : SpatialPoint → ℝ,
      ContinuousOn h_ext {z : SpatialPoint | 0 ≤ z 2} ∧
      (∀ z ∈ spatialH, h_ext z = h z) ∧
      (∀ z : SpatialPoint, z 2 = 0 → h_ext z = 0) := by
  have htail := KerRealWeightedBallTail1162.weighted_ball_tail_bound1162
    h h_smooth h_nonneg h_subharm h_int
  refine ⟨htail, ?_, ?_⟩
  · exact KerRealHeightTail1157.height_tail_tendsto_zero
      (fun z : SpatialPoint => h z / (z 2)^4) h_int
  · let K : ℝ := ∫ w : SpatialPoint, h w / (w 2)^4 ∂spatialMeasure
    have hK : 0 ≤ K := integral_nonneg_of_ae (weighted_nonneg_ae h h_nonneg)
    have hc : 0 ≤ (243 / (8 * Real.pi) : ℝ) := by positivity
    have hbound : ∀ z : SpatialPoint, 0 < z 2 →
        0 ≤ h z ∧ h z ≤ ((243 / (8 * Real.pi)) * K) * z 2 := by
      intro z hz
      refine ⟨h_nonneg z hz, ?_⟩
      calc
        h z ≤ (243 / (8 * Real.pi)) * (z 2) *
            ∫ w in {w : SpatialPoint | z 2 / 2 ≤ w 2},
              h w / (w 2)^4 ∂spatialMeasure := htail z hz
        _ ≤ (243 / (8 * Real.pi)) * (z 2) * K :=
          mul_le_mul_of_nonneg_left (weighted_tail_le_total h h_nonneg h_int _)
            (mul_nonneg hc hz.le)
        _ = ((243 / (8 * Real.pi)) * K) * z 2 := by ring
    exact ⟨(fun z => if 0 < z 2 then h z else 0),
      KerRealLinearFloorTrace1157.continuous_zero_floor_extension
        h h_smooth.continuousOn ((243 / (8 * Real.pi)) * K)
        (mul_nonneg hc hK) hbound⟩

end KerRealScalarBallMeanTrace1140
