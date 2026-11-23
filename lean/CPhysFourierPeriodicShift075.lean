import CPhysFramePeriodicity057
import CPhysCartesianFourierIntegrand065
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix
namespace CPhysFourierPeriodicShift075

/-- Integer modes of either sign have the literal full-circle period. -/
theorem phase_full_circle_periodic (m : Int) :
    Function.Periodic (KWCPhys363.phase m) (2 * Real.pi) := by
  intro a
  unfold KWCPhys363.phase
  have he : Complex.I * (m : Complex) * ((a + 2 * Real.pi : Real) : Complex) =
      Complex.I * (m : Complex) * (a : Complex) + (m : Complex) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Congruence of the actual matrix nonsingular inverse, not a replacement frame. -/
theorem inverse_full_circle_periodic :
    Function.Periodic KWCPhys363.Uinv (2 * Real.pi) := by
  intro a
  exact congrArg (fun B : KWCPhys363.Mat24 => B⁻¹)
    (CPhysFramePeriodicity057.U_periodic a)

/-- Smoothness supplies genuine angular continuity, including arbitrary shifts. -/
theorem shifted_kernel_continuous
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : Int) (t : Real)
    (z : KWCPhys363.Cartesian) (phi : Real) :
    Continuous (fun a : Real => fun k : Fin 24 =>
      KWCPhys363.phase (-n) (a + phi) *
        KWCPhys363.mv (KWCPhys363.Uinv (a + phi))
          (fun i : Fin 24 =>
            (KWCPhys363.sourceValue v
              ((Real.exp t) •
                ![Real.cos (a + phi) * z 0 - Real.sin (a + phi) * z 1,
                  Real.sin (a + phi) * z 0 + Real.cos (a + phi) * z 1,
                  z 2]) i : Complex)) k) := by
  have hc : Continuous (fun a : Real => (z, a + phi)) :=
    continuous_const.prod_mk (continuous_id.add continuous_const)
  have hs := (CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff
    v hv n t).continuous
  have hh := hs.comp hc
  dsimp only [Function.comp_def] at hh
  exact hh

/-- The shifted integrand is integrable on every finite real interval. -/
theorem shifted_kernel_intervalIntegrable
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : Int) (t : Real)
    (z : KWCPhys363.Cartesian) (phi a b : Real) :
    IntervalIntegrable (fun alpha : Real => fun k : Fin 24 =>
      KWCPhys363.phase (-n) (alpha + phi) *
        KWCPhys363.mv (KWCPhys363.Uinv (alpha + phi))
          (fun i : Fin 24 =>
            (KWCPhys363.sourceValue v
              ((Real.exp t) •
                ![Real.cos (alpha + phi) * z 0 - Real.sin (alpha + phi) * z 1,
                  Real.sin (alpha + phi) * z 0 + Real.cos (alpha + phi) * z 1,
                  z 2]) i : Complex)) k) volume a b :=
  (shifted_kernel_continuous v hv n t z phi).intervalIntegrable a b

theorem fourier_kernel_periodic
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (z : KWCPhys363.Cartesian) :
    let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
      fun z alpha k =>
        KWCPhys363.phase (-n) alpha *
          KWCPhys363.mv (KWCPhys363.Uinv alpha)
            (fun i : Fin 24 =>
              (KWCPhys363.sourceValue v
                ((Real.exp t) •
                  ![Real.cos alpha * z 0 - Real.sin alpha * z 1,
                    Real.sin alpha * z 0 + Real.cos alpha * z 1,
                    z 2]) i : ℂ)) k
    Function.Periodic (K z) (2 * Real.pi)  := by
  intro K a
  funext k
  dsimp only [K]
  simp only [phase_full_circle_periodic (-n) a,
    inverse_full_circle_periodic a, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem fourier_kernel_integral_shift
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (z : KWCPhys363.Cartesian) (phi : ℝ) :
    let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
      fun z alpha k =>
        KWCPhys363.phase (-n) alpha *
          KWCPhys363.mv (KWCPhys363.Uinv alpha)
            (fun i : Fin 24 =>
              (KWCPhys363.sourceValue v
                ((Real.exp t) •
                  ![Real.cos alpha * z 0 - Real.sin alpha * z 1,
                    Real.sin alpha * z 0 + Real.cos alpha * z 1,
                    z 2]) i : ℂ)) k
    IntervalIntegrable (K z) volume (0 : ℝ) (2 * Real.pi) ∧
      (∫ alpha in (0 : ℝ)..(2 * Real.pi), K z (alpha + phi)) =
        (∫ alpha in (0 : ℝ)..(2 * Real.pi), K z alpha)  := by
  intro K
  dsimp only [K]
  constructor
  · simpa only [add_zero] using
      shifted_kernel_intervalIntegrable v hv n t z 0 0 (2 * Real.pi)
  · rw [intervalIntegral.integral_comp_add_right (K z) phi]
    simpa only [zero_add, add_comm (2 * Real.pi) phi] using
      (fourier_kernel_periodic v hv n t z).intervalIntegral_add_eq phi 0
end CPhysFourierPeriodicShift075
