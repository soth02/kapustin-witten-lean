import KerRealRadialSolve1027
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealNamedPotentialIdentity1063

/-- Fixed-interval quadratic substitution `u = v ^ 2` on `[0, 1]`, valid for every continuous `h`
and every real `s` (including `s ≤ 0`):
`∫ u in 0..1, √u * h (s * u) = 2 * wavg 2 h s`. -/
theorem integral_sqrt_mul_eq_two_wavg2 (h : ℝ → ℝ) (hh : Continuous h) (s : ℝ) :
    (∫ u in (0 : ℝ)..1, Real.sqrt u * h (s * u)) =
      2 * KerRealRadialSolve1027.wavg 2 h s := by
  have hf : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by
    intro v _
    convert hasDerivAt_pow 2 v using 1
    push_cast
    ring
  have hf' : ContinuousOn (fun v : ℝ => 2 * v) (Set.uIcc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun v : ℝ => 2 * v).continuousOn
  have hg : Continuous (fun u : ℝ => Real.sqrt u * h (s * u)) := by fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv hf hf' hg
  have hend0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hend1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hend0, hend1] at hsub
  rw [← hsub, KerRealRadialSolve1027.wavg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_sq hv.1]
  ring

/-- First discriminating identity: for every continuous `h : ℝ → ℝ` and every real `s`,
`(1/4) * ∫₀¹ √u * h(s * u) du = radialA h s`. -/
theorem quarter_integral_sqrt_mul_eq_radialA (h : ℝ → ℝ) (hh : Continuous h) (s : ℝ) :
    (1 / 4 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt u * h (s * u)) =
      KerRealRadialSolve1027.radialA h s := by
  rw [integral_sqrt_mul_eq_two_wavg2 h hh s, KerRealRadialSolve1027.radialA]
  ring

/-- Linearity of `wavg 2` under subtraction of continuous profiles, at any real `s`. -/
theorem wavg2_sub (h1 h2 : ℝ → ℝ) (hh1 : Continuous h1) (hh2 : Continuous h2) (s : ℝ) :
    KerRealRadialSolve1027.wavg 2 h1 s - KerRealRadialSolve1027.wavg 2 h2 s =
      KerRealRadialSolve1027.wavg 2 (fun t => h1 t - h2 t) s := by
  simp only [KerRealRadialSolve1027.wavg]
  have hi1 : IntervalIntegrable (fun v : ℝ => v ^ 2 * h1 (s * v ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun v : ℝ => v ^ 2 * h1 (s * v ^ 2)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun v : ℝ => v ^ 2 * h2 (s * v ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun v : ℝ => v ^ 2 * h2 (s * v ^ 2)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi1 hi2]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  ring

/-- Linearity of `radialA` under subtraction of continuous profiles, at any real `s`. -/
theorem radialA_sub (h1 h2 : ℝ → ℝ) (hh1 : Continuous h1) (hh2 : Continuous h2) (s : ℝ) :
    KerRealRadialSolve1027.radialA h1 s - KerRealRadialSolve1027.radialA h2 s =
      KerRealRadialSolve1027.radialA (fun t => h1 t - h2 t) s := by
  simp only [KerRealRadialSolve1027.radialA]
  linear_combination (wavg2_sub h1 h2 hh1 hh2 s) / 2

theorem integral_potential_eq_radialP
    (h1 h2 : ℝ → ℝ) (hh1 : Continuous h1) (hh2 : Continuous h2) (R s : ℝ) :
    -(∫ t in s..R,
      ((1 / 4 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt u * h1 (t * u))) -
      ((1 / 4 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt u * h2 (t * u)))) =
      KerRealRadialSolve1027.radialP (fun t => h1 t - h2 t) R s := by
  have hcongr :
      (∫ t in s..R,
        ((1 / 4 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt u * h1 (t * u))) -
        ((1 / 4 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt u * h2 (t * u)))) =
      ∫ t in s..R, KerRealRadialSolve1027.radialA (fun t => h1 t - h2 t) t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [quarter_integral_sqrt_mul_eq_radialA h1 hh1 t,
      quarter_integral_sqrt_mul_eq_radialA h2 hh2 t,
      radialA_sub h1 h2 hh1 hh2 t]
  rw [hcongr, KerRealRadialSolve1027.radialP, intervalIntegral.integral_symm s R]
end KerRealNamedPotentialIdentity1063
