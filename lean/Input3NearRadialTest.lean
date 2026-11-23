import Input3NearVolume
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
namespace Input3NearVolume

/-- A one-dimensional radial integrability test, including profiles that vanish almost everywhere. -/
theorem radial_integrable {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ t, 0 ≤ f t)
    (hi : IntegrableOn (fun t => t^3*f t) (Ioi (0:ℝ))) : Integrable (fun z : E => f ‖z‖) := by
  let g (t : ℝ) := (Ioc (1:ℝ) 2).indicator (fun u : ℝ => (u^3)⁻¹) t
  let h (t : ℝ) := (Ioc (1:ℝ) 2).indicator (fun _ => (1:ℝ)) t
  have he (t : ℝ) : t^3*g t = h t := by
    by_cases ht : t ∈ Ioc (1:ℝ) 2
    · have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      simp [g,h,indicator_of_mem ht,ht0.ne']
    · simp [g,h,indicator_of_not_mem ht]
  have hg (t : ℝ) : 0 ≤ g t := by
    by_cases ht : t ∈ Ioc (1:ℝ) 2
    · have ht0 : 0 ≤ t := zero_le_one.trans ht.1.le
      simp [g,indicator_of_mem ht]; positivity
    · simp [g,indicator_of_not_mem ht]
  have hh : Integrable h := (integrableOn_const.mpr (Or.inr (measure_Ioc_lt_top (μ := volume)))).integrable_indicator measurableSet_Ioc
  have hh1 : (∫ t in Ioi (0:ℝ), h t) = 1 := by
    rw [show h = (Ioc (1:ℝ) 2).indicator (fun _ => (1:ℝ)) from rfl,
      setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (show Ioc (1:ℝ) 2 ⊆ Ioi 0 from fun _ ht => zero_lt_one.trans ht.1),
      setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have hr : Integrable (fun z : E => (f+g) ‖z‖) := by
    apply Integrable.of_integral_ne_zero
    rw [polar]
    simp only [Pi.add_apply,mul_add,he,integral_add hi hh.integrableOn,hh1]
    have hnn : 0 ≤ ∫ t in Ioi (0:ℝ), t^3*f t := integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (pow_nonneg ht.le _) (hn _))
    apply ne_of_gt
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hnn) (by positivity)
  refine hr.mono' ((hm.comp measurable_norm).aestronglyMeasurable) (.of_forall (fun z => ?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
  exact le_add_of_nonneg_right (hg _)

theorem uniform_of_one_dimensional (p : Point) (hy : 0 < p 3) (f : ℝ → ℝ)
    (hm : Measurable f) (hn : ∀ t, 0 ≤ f t) (hs : ∀ t, 3/64 < t → f t = 0)
    (hi : IntegrableOn (fun t => t^3 * f t) (Ioi (0:ℝ))) :
    Integrable (profile p f) sourceMeasure ∧
      (∫ q, profile p f q ∂sourceMeasure) ≤ 32 * ∫ t in Ioi (0:ℝ), t^3 * f t :=
  uniform p hy f hm hn hs (radial_integrable hm hn hi)

end Input3NearVolume
