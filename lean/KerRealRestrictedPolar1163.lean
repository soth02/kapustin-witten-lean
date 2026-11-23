import KerRealPolarTransport1163

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KerRealCylinderPolarMass1163
open KWKerRealSourceBindCore717

/-- The same open upper hemisphere and strict exterior radius as the consumer. -/
theorem upper_exterior_polar (R : ℝ) (hR : 0 < R)
    (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in {x : Space | 0 < x 2 ∧ R < ‖x‖}, f x) =
      ∫⁻ p : Sphere, ∫⁻ r in Ioi R,
        ENNReal.ofReal (r ^ 2) * f (r • p.val) ∂volume ∂area := by
  let s : Set Space := {x | 0 < x 2 ∧ R < ‖x‖}
  have hc : Continuous (fun x : Space => x 2) := continuous_apply 2
  have hs : MeasurableSet s :=
    (isOpen_lt (show Continuous (fun _ : Space => (0 : ℝ)) from continuous_const)
      hc).measurableSet.inter
      (isOpen_lt (show Continuous (fun _ : Space => R) from continuous_const)
        continuous_norm).measurableSet
  have hu : MeasurableSet upper := upper_open.measurableSet
  have hpn (p : Sphere) : ‖p.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  rw [← lintegral_indicator hs f, polar_lintegral _ (hf.indicator hs)]
  change (∫⁻ p : Sphere, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * s.indicator f (r • p.val) ∂volume ∂roundArea) = _
  rw [area, ← lintegral_indicator hu]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ upper
  · rw [indicator_of_mem hp]
    have heq :
        (fun r => ENNReal.ofReal (r ^ 2) * s.indicator f (r • p.val)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Ioi R).indicator (fun r => ENNReal.ofReal (r ^ 2) * f (r • p.val)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hmem : r • p.val ∈ s ↔ R < r := by
        change (0 < (r • p.val) 2 ∧ R < ‖r • p.val‖) ↔ R < r
        simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr0, hpn p, mul_one]
        exact and_iff_right (mul_pos hr0 hp)
      by_cases hrr : R < r
      · rw [indicator_of_mem (hmem.mpr hrr),
          indicator_of_mem (show r ∈ Ioi R from hrr)]
      · rw [indicator_of_not_mem (hmem.not.mpr hrr),
          indicator_of_not_mem (show r ∉ Ioi R from hrr),
          mul_zero]
    rw [lintegral_congr_ae heq, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hR.le)]
  · rw [indicator_of_not_mem hp]
    have heq : (fun r => ENNReal.ofReal (r ^ 2) * s.indicator f (r • p.val))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hnot : r • p.val ∉ s := by
        intro hx
        have hx' : 0 < r * p.val 2 := hx.1
        exact hp ((mul_pos_iff_of_pos_left hr).mp hx')
      simp [indicator_of_not_mem hnot]
    rw [lintegral_congr_ae heq]
    simp only [Pi.zero_apply, lintegral_zero]

/-- Radial density cancellation on the strictly positive radius domain. -/
theorem upper_exterior_weighted_polar (R : ℝ) (hR : 0 < R)
    (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in {x : Space | 0 < x 2 ∧ R < ‖x‖},
      f x / ENNReal.ofReal (‖x‖ ^ 2)) =
      ∫⁻ p : Sphere, ∫⁻ r in Ioi R, f (r • p.val) ∂volume ∂area := by
  rw [upper_exterior_polar R hR _ (hf.div (measurable_norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr
  intro p
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hR.trans hr
  have hpn : ‖p.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hpn, mul_one]
  exact ENNReal.mul_div_cancel
    (by simpa using (sq_pos_of_pos hr0).ne') ENNReal.ofReal_ne_top

end KerRealCylinderPolarMass1163
