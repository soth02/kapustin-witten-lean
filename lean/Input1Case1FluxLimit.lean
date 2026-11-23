import Input1CollarLimit
import Input1StepACutoff
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 Input1StepACutoff
open scoped Topology
namespace Input1Case1FluxLimit

/-- The signed error in integrating the angular divergence against a height cutoff
tends to zero for any normal component whose absolute value divided by height is integrable. -/
theorem boundary_flux (J : Sphere → ℝ) (hm : AEStronglyMeasurable J area)
    (hw : Integrable (fun p => |J p| / tau p) area) :
    Tendsto (fun e : ℝ => ∫ p, deriv (chi e) (tau p) * J p ∂area) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := exists_chi_deriv_bound
  have hepos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have upper_ae : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  have hme (e : ℝ) : AEStronglyMeasurable (fun p => deriv (chi e) (tau p) * J p) area :=
    (((chi_smooth e).continuous_deriv (by simp)).comp continuous_tau).aestronglyMeasurable.mul hm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := area) (l := 𝓝[>] (0 : ℝ))
    (F := fun e (p : Sphere) => deriv (chi e) (tau p) * J p) (f := fun _ => (0 : ℝ))
    (fun p => (2*C) * (|J p| / tau p)) (Eventually.of_forall hme) ?_ (hw.const_mul _) ?_
  · simpa using h
  · filter_upwards [hepos] with e he
    filter_upwards [upper_ae] with p hp
    have ht : 0 < tau p := hp
    by_cases hc : tau p ∈ Set.Icc e (2*e)
    · have hder : |deriv (chi e) (tau p)| ≤ (2*C)/(tau p) := by
        apply (hb e he _).trans
        rw [div_le_div_iff₀ he ht]
        nlinarith [mul_le_mul_of_nonneg_left hc.2 hC]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right hder (abs_nonneg _)).trans_eq (by ring)
    · rw [chi_deriv_off he hc, zero_mul, norm_zero]
      positivity
  · filter_upwards [upper_ae] with p hp
    apply tendsto_const_nhds.congr'
    have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e < tau p / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (show 0 < tau p from hp)))
    filter_upwards [hepos,small] with e he hs
    have hoff : tau p ∉ Set.Icc e (2*e) := fun h => by linarith [h.2]
    rw [chi_deriv_off he hoff, zero_mul]

theorem cutoff_integral (F : Sphere → ℝ) (hF : Integrable F area) :
    Tendsto (fun e : ℝ => ∫ p, chi e (tau p) * F p ∂area) (𝓝[>] 0) (𝓝 (∫ p, F p ∂area)) := by
  have hepos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖F p‖)
  · exact Eventually.of_forall (fun e => ((chi_smooth e).continuous.comp continuous_tau).aestronglyMeasurable.mul hF.aestronglyMeasurable)
  · exact Eventually.of_forall (fun e => ae_of_all area fun p => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (chi_le_one _ _))
  · exact hF.norm
  · filter_upwards [show ∀ᵐ p ∂area, p ∈ upper from ae_restrict_mem upper_open.measurableSet] with p hp
    apply tendsto_const_nhds.congr'
    have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e < tau p / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (show 0 < tau p from hp)))
    filter_upwards [hepos,small] with e he hs
    rw [chi_one he (show 2*e ≤ tau p by linarith), one_mul]

/-- Passing from the compactly tested angular divergence to its full-sphere integral
requires no equatorial trace of the current. The sign is fixed by integration by parts. -/
theorem integral_zero (F J : Sphere → ℝ) (hF : Integrable F area)
    (hm : AEStronglyMeasurable J area) (hw : Integrable (fun p => |J p| / tau p) area)
    (hcompact : ∀ e > 0, (∫ p, chi e (tau p) * F p ∂area) =
        -(1/2 : ℝ) * ∫ p, deriv (chi e) (tau p) * J p ∂area) :
    ∫ p, F p ∂area = 0 := by
  have hright := (boundary_flux J hm hw).const_mul (-(1/2 : ℝ))
  apply tendsto_nhds_unique (cutoff_integral F hF)
  rw [mul_zero] at hright
  apply hright.congr'
  filter_upwards [show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin] with e he
  exact (hcompact e he).symm

end Input1Case1FluxLimit
#print axioms Input1Case1FluxLimit.integral_zero
