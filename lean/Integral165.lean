import Margin165

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PoissonInterior165

theorem finite_area : IsFiniteMeasure PoissonC161.area := by
  unfold PoissonC161.area
  infer_instance

theorem sign_bound (t : ℝ) : |PoissonC161.sign t| ≤ 1 := by
  unfold PoissonC161.sign
  split_ifs <;> norm_num

theorem measurable_sign : Measurable PoissonC161.sign := by
  unfold PoissonC161.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

theorem kernel_continuous_sphere (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    Continuous (PoissonC161.areaKernel x) := by
  apply continuous_const.div
    (continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow 3))
  intro w
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (interior_ne_sphere x hx w))))

theorem integrand_measurable (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    AEStronglyMeasurable (fun w : PoissonC161.S => PoissonC161.areaKernel x w *
      PoissonC161.sign ((w : PoissonC161.E) 2)) PoissonC161.area := by
  apply ((kernel_continuous_sphere x hx).measurable.mul
    (measurable_sign.comp ?_)).aestronglyMeasurable
  exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).measurable

theorem kernel_integrable (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    Integrable (PoissonC161.areaKernel x) PoissonC161.area := by
  letI := finite_area
  have h := (kernel_continuous_sphere x hx).continuousOn.integrableOn_compact
    (μ := PoissonC161.area) isCompact_univ
  simpa only [IntegrableOn, Measure.restrict_univ] using h

theorem integrand_integrable (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    Integrable (fun w : PoissonC161.S => PoissonC161.areaKernel x w *
      PoissonC161.sign ((w : PoissonC161.E) 2)) PoissonC161.area := by
  apply (kernel_integrable x hx).norm.mono' (integrand_measurable x hx)
  exact Filter.Eventually.of_forall fun w => by
    rw [norm_mul, Real.norm_eq_abs (PoissonC161.sign _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sign_bound _)

end PoissonInterior165
