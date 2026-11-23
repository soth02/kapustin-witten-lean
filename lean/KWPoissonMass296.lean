import KWPoissonMassInterior293
import KWPoissonMassOne293

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace KWPoissonMass296

/-- Unconditional normalization of the literal area Poisson kernel in the strict interior. -/
theorem mass_one (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area = 1 :=
  KWPoissonMassOne293.mass_one_of_harmonic
    KWPoissonMassInterior293.mass_interior.1
    KWPoissonMassInterior293.mass_interior.2 x hx

/-- The integrability side clause is already supplied by the accepted import chain. -/
theorem kernel_integrable (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    Integrable (PoissonC161.areaKernel x) PoissonC161.area :=
  InteriorMass165.kernel_integrable x hx

/-- The inherited mass event, with every analytic supplier discharged. -/
theorem mass (x : PoissonC161.E) (hx : ‖x‖ < 1) :
    Integrable (PoissonC161.areaKernel x) PoissonC161.area ∧
      (∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area) = 1 :=
  ⟨kernel_integrable x hx, mass_one x hx⟩

theorem kernel_nonneg (x : PoissonC161.E) (hx : ‖x‖ < 1) (w : PoissonC161.S) :
    0 ≤ PoissonC161.areaKernel x w := by
  unfold PoissonC161.areaKernel
  apply div_nonneg
  · have hn := norm_nonneg x
    nlinarith
  · positivity

theorem weighted_norm_le (x : PoissonC161.E) (hx : ‖x‖ < 1)
    (b : PoissonC161.S → ℝ) (A : ℝ) (hb : ∀ w, |b w| ≤ A) (w : PoissonC161.S) :
    ‖PoissonC161.areaKernel x w * b w‖ ≤ PoissonC161.areaKernel x w * A := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg x hx w)]
  exact mul_le_mul_of_nonneg_left (hb w) (kernel_nonneg x hx w)

theorem weighted_integrable (x : PoissonC161.E) (hx : ‖x‖ < 1)
    (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (A : ℝ) (hb : ∀ w, |b w| ≤ A) :
    Integrable (fun w => PoissonC161.areaKernel x w * b w) PoissonC161.area := by
  apply ((kernel_integrable x hx).mul_const A).mono'
    ((InteriorMass165.kernel_continuous x hx).measurable.mul hbm).aestronglyMeasurable
  exact Filter.Eventually.of_forall (weighted_norm_le x hx b A hb)

/-- The absolute-value clause consumed by positive-amplitude C1 assembly.
    This proves the bound, not the remaining C1 clauses. -/
theorem bounded_weight (x : PoissonC161.E) (hx : ‖x‖ < 1)
    (b : PoissonC161.S → ℝ) (_hbm : Measurable b)
    (A : ℝ) (_hA : 0 ≤ A) (hb : ∀ w, |b w| ≤ A) :
    |∫ w : PoissonC161.S, PoissonC161.areaKernel x w * b w ∂PoissonC161.area| ≤ A := by
  have h := norm_integral_le_of_norm_le ((kernel_integrable x hx).mul_const A)
    (Filter.Eventually.of_forall (weighted_norm_le x hx b A hb))
  rw [Real.norm_eq_abs, integral_mul_const, mass_one x hx, one_mul] at h
  exact h

end KWPoissonMass296
