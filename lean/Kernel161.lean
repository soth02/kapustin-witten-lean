import PoissonC161
import Final652

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PoissonC161

noncomputable abbrev S := Metric.sphere (0 : E) 1
noncomputable def area : Measure S := (volume : Measure E).toSphere
noncomputable def probability : Measure S := ENNReal.ofReal (1 / (4 * Real.pi)) • area

/-- Unit-radius Poisson kernel against Euclidean area, not probability. -/
noncomputable def areaKernel (x : E) (w : S) : ℝ :=
  (1 - ‖x‖ ^ 2) / (4 * Real.pi * ‖x - (w : E)‖ ^ 3)

/-- The matching kernel when the sphere measure is normalized to mass one. -/
noncomputable def probabilityKernel (x : E) (w : S) : ℝ :=
  (1 - ‖x‖ ^ 2) / ‖x - (w : E)‖ ^ 3

theorem sphere_area : area.real Set.univ = 4 * Real.pi :=
  KWNewtonCutoff652.sphere_mass

theorem areaKernel_center (w : S) : areaKernel 0 w = 1 / (4 * Real.pi) := by
  have hw : ‖(w : E)‖ = 1 := by simpa using w.property
  simp [areaKernel, hw]

theorem probabilityKernel_center (w : S) : probabilityKernel 0 w = 1 := by
  have hw : ‖(w : E)‖ = 1 := by simpa using w.property
  simp [probabilityKernel, hw]

theorem area_mass_center : (∫ w, areaKernel 0 w ∂area) = 1 := by
  simp_rw [areaKernel_center]
  rw [integral_const, sphere_area]
  simp only [smul_eq_mul]
  field_simp

theorem probability_integral_const (v : ℝ) : (∫ _ : S, v ∂probability) = v := by
  rw [probability, integral_smul_measure, integral_const, sphere_area]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  field_simp

theorem probability_mass_center : (∫ w, probabilityKernel 0 w ∂probability) = 1 := by
  simp_rw [probabilityKernel_center]
  exact probability_integral_const 1

theorem wrong_measure_center : (∫ w, areaKernel 0 w ∂probability) = 1 / (4 * Real.pi) := by
  simp_rw [areaKernel_center]
  exact probability_integral_const _

theorem normalization_mutant : ¬ (∫ w, areaKernel 0 w ∂probability) = 1 := by
  rw [wrong_measure_center]
  have hp := Real.two_le_pi
  intro h
  have h' : (1 : ℝ) = 4 * Real.pi := (div_eq_one_iff_eq (by positivity)).mp h
  linarith

end PoissonC161
