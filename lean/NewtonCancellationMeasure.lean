import NewtonCancellationMajorant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute integrability after the Holder cancellation, with literal
three-dimensional volume and an explicit local radius exponent. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonCancellation
open KWA3ScalarRescaleDefs MeasureTheory Set Filter Metric Real

def truncatedRadial (R : ℝ) : Spatial→ℝ :=
  (scalarBox R).indicator (fun x=>‖x‖^(-8/3:ℝ))

theorem scalar_box_measurable (R : ℝ) : MeasurableSet (scalarBox R) := measurableSet_ball

theorem truncated_radial_measurable (R : ℝ) : Measurable (truncatedRadial R) :=
  (measurable_norm.pow_const _).indicator (scalar_box_measurable R)

theorem truncated_radial_nonneg (R : ℝ) (x : Spatial) : 0≤truncatedRadial R x :=
  indicator_nonneg (fun x _=>Real.rpow_nonneg (norm_nonneg x) _) x

theorem truncated_radial_bound (R : ℝ) :
    ∀ᵐx : Spatial,truncatedRadial R x≤productMajorant R x := by
  filter_upwards [ae_coordinates_nonzero] with x hx
  by_cases hmem : x∈scalarBox R
  · have hn : ‖x‖≤R := (by simpa [scalarBox,mem_ball,dist_zero_right] using hmem : ‖x‖<R).le
    simpa only [truncatedRadial,indicator_of_mem hmem] using inverse_power_bound R x hn hx
  · simp only [truncatedRadial,indicator_of_not_mem hmem]
    exact product_nonneg R x

theorem truncated_radial_integrable (R : ℝ) : Integrable (truncatedRadial R) := by
  apply (product_integrable R).mono' (truncated_radial_measurable R).aestronglyMeasurable
  filter_upwards [truncated_radial_bound R] with x hx
  simpa only [Real.norm_of_nonneg (truncated_radial_nonneg R x)] using hx

theorem truncated_radial_integral (R : ℝ) (hR : 0≤R) :
    ∫x : Spatial,truncatedRadial R x≤5832*R^(1/3:ℝ) := by
  calc
    _ ≤ ∫x : Spatial,productMajorant R x :=
      integral_mono_ae (truncated_radial_integrable R) (product_integrable R)
        (truncated_radial_bound R)
    _ = _ := product_integral R hR

theorem cancelled_power (x : Spatial) (hx : x≠0) :
    ‖x‖^(-3:ℝ)*‖x‖^(1/3:ℝ)=‖x‖^(-8/3:ℝ) := by
  rw [←Real.rpow_add (norm_pos_iff.mpr hx)]
  norm_num

def increment (R : ℝ) (g : Spatial→ℝ) : Spatial→ℝ :=
  (scalarBox R).indicator (fun x=>g x-g 0)

theorem increment_aestronglyMeasurable (R : ℝ) (g : Spatial→ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R))) :
    AEStronglyMeasurable (increment R g) volume := by
  exact (aestronglyMeasurable_indicator_iff (scalar_box_measurable R)).mpr
    (hg.sub aestronglyMeasurable_const)

theorem increment_bound (R F : ℝ) (hF : 0≤F) (g : Spatial→ℝ)
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) (x : Spatial) :
    |increment R g x|≤F*‖x‖^(1/3:ℝ) := by
  by_cases hx : x∈scalarBox R
  · simpa only [increment,indicator_of_mem hx] using hh x hx
  · simp only [increment,indicator_of_not_mem hx,abs_zero]
    exact mul_nonneg hF (Real.rpow_nonneg (norm_nonneg x) _)

end KWNewtonCancellation
