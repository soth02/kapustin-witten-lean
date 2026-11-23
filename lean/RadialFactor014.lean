import Polar634
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Metric Set
namespace Input1PolarFactor014
theorem radial_factor
    (chi : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hbulk : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (chi ‖x‖ / ‖x‖) * h (‖x‖⁻¹ • x))) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
      (chi ‖x‖ / ‖x‖) * h (‖x‖⁻¹ • x)) =
      (∫ r in Ioi (0 : ℝ), r * chi r) *
        (∫ omega : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          h (omega : EuclideanSpace ℝ (Fin 3))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere))  := by
  rw [Polar634.polar_integral_nonradial _ hbulk]
  have hn (r : ℝ) (hr : 0 < r)
      (omega : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      ‖r • (omega : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere omega, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
  have hi (r : ℝ) (hr : 0 < r)
      (omega : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      r ^ 2 * ((chi ‖r • (omega : EuclideanSpace ℝ (Fin 3))‖ /
        ‖r • (omega : EuclideanSpace ℝ (Fin 3))‖) *
        h (‖r • (omega : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
          (r • (omega : EuclideanSpace ℝ (Fin 3))))) =
        (r * chi r) * h (omega : EuclideanSpace ℝ (Fin 3)) := by
    rw [hn r hr omega, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
    field_simp
    <;> ring
  calc
    _ = ∫ omega : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∫ r in Ioi (0 : ℝ), (r * chi r) * h (omega : EuclideanSpace ℝ (Fin 3)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun omega =>
        setIntegral_congr_fun measurableSet_Ioi fun r hr => hi r hr omega
    _ = _ := by
      simp only [integral_mul_const, integral_const_mul]

end Input1PolarFactor014
