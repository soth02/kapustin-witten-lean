import KerRealPompeiuPointEvaluationStatement792
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
noncomputable section
namespace KerRealPompeiuPointEvaluation792
open MeasureTheory Set
/-- Continuity includes the collapsed radius zero. This is an angular integral,
not a contour integral and not yet an integral over planar area. -/
theorem angular_integral_continuous (f : ℂ → ℂ) (hf : Continuous f) (c : ℂ) :
    Continuous (fun r : ℝ => ∫ θ : ℝ in (0)..(2 * Real.pi),
      f (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  have hj : Continuous (Function.uncurry (fun (r θ : ℝ) =>
      f (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
    exact hf.comp (continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))))
  have hi : Continuous (fun r : ℝ => ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      f (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    continuous_parametric_integral_of_continuous hj isCompact_Icc
  have he (r : ℝ) :
      (∫ θ : ℝ in (0)..(2 * Real.pi),
        f (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        f (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc]
  simpa only [he] using hi

/-- The inner circle limit needed by the disk route. No singular quotient,
polar change of variables, or point-evaluation inequality is asserted. -/
theorem angular_integral_tendsto_center (f : ℂ → ℂ) (hf : Continuous f) (c : ℂ) :
    Filter.Tendsto (fun r : ℝ => ∫ θ : ℝ in (0)..(2 * Real.pi),
      f (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (nhds 0) (nhds ((2 * Real.pi) • f c)) := by
  have h := (angular_integral_continuous f hf c).continuousAt (x := (0 : ℝ))
  simpa only [Complex.ofReal_zero, zero_mul, add_zero,
    intervalIntegral.integral_const, sub_zero] using h.tendsto

/-- The same inner-circle limit in the logarithmic radius used by Green's
identity. The angular orientation is counterclockwise. -/
theorem log_angular_integral_tendsto_center (f : ℂ → ℂ) (hf : Continuous f) (c : ℂ) :
    Filter.Tendsto (fun s : ℝ => ∫ θ : ℝ in (0)..(2 * Real.pi),
      f (c + Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)))
      Filter.atBot (nhds ((2 * Real.pi) • f c)) := by
  have h := (angular_integral_tendsto_center f hf c).comp Real.tendsto_exp_atBot
  simpa only [Function.comp_def, Complex.exp_add, ← Complex.ofReal_exp] using h

end KerRealPompeiuPointEvaluation792
