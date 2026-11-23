import KerRealRadialSolve1027
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option autoImplicit false
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealScaledRadialCumulative1062

/-- For any globally smooth `b : ℝ → ℝ` and real parameters `c, a`, the scaled profile
`t ↦ (a ^ 3)⁻¹ * b (t / a ^ 2) / c` is continuous on `ℝ`. -/
theorem continuous_scaled_profile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a : ℝ) :
    Continuous (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c) := by
  have hbc : Continuous b := hb.continuous
  fun_prop

/-- Explicit compact-interval integrability of the unscaled weighted integrand `v ↦ √v * b v`
on `0..(s / a ^ 2)` for globally smooth `b`. -/
theorem intervalIntegrable_sqrt_mul_profile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (a s : ℝ) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt v * b v) volume (0 : ℝ) (s / a ^ 2) :=
  (Real.continuous_sqrt.mul hb.continuous).intervalIntegrable (0 : ℝ) (s / a ^ 2)

/-- Explicit compact-interval integrability of the scaled weighted integrand
`t ↦ √t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)` on `0..s` for globally smooth `b`. -/
theorem intervalIntegrable_sqrt_mul_scaled_profile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a s : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c))
      volume (0 : ℝ) s :=
  (Real.continuous_sqrt.mul (continuous_scaled_profile b hb c a)).intervalIntegrable (0 : ℝ) s

/-- From accepted `KerRealRadialSolve1027.sqrt_mass_eq` and the original definition
`radialA h s = wavg 2 h s / 2`, the weighted mass up to `s ≥ 0` equals
`4 * s * √s * radialA h s`. -/
theorem radialA_sqrt_mass_eq
    (h : ℝ → ℝ) (hhc : Continuous h) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, Real.sqrt t * h t) =
      4 * s * Real.sqrt s * KerRealRadialSolve1027.radialA h s := by
  rw [KerRealRadialSolve1027.sqrt_mass_eq h hhc s hs, KerRealRadialSolve1027.radialA]
  ring

/-- First discriminator: `radialA_sqrt_mass_eq` applied to the scaled profile
`t ↦ (a ^ 3)⁻¹ * b (t / a ^ 2) / c` at `s ≥ 0`, before the `t = a ^ 2 * v` substitution. -/
theorem scaled_radialA_sqrt_mass_eq
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c a s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) =
      4 * s * Real.sqrt s *
        KerRealRadialSolve1027.radialA (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c) s :=
  radialA_sqrt_mass_eq (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c)
    (continuous_scaled_profile b hb c a) s hs

/-- Positive-scale substitution `t = a ^ 2 * v` (`0 < a`, `0 ≤ s`):
the scaled weighted mass on `0..s` reduces to `(∫ v in 0..(s / a ^ 2), √v * b v) / c`. -/
theorem scaled_sqrt_mass_change_of_variables
    (b : ℝ → ℝ) (c a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) =
      (∫ v in (0 : ℝ)..(s / a ^ 2), Real.sqrt v * b v) / c := by
  have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have ha3_ne : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  have hsub :=
    intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := s / a ^ 2) (c := a ^ 2)
      (fun t : ℝ => Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) ha2_ne
  rw [mul_zero, mul_div_cancel₀ s ha2_ne, smul_eq_mul] at hsub
  have hsub' :
      (∫ t in (0 : ℝ)..s, Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) =
        a ^ 2 * ∫ v in (0 : ℝ)..(s / a ^ 2),
          Real.sqrt (a ^ 2 * v) * ((a ^ 3)⁻¹ * b (a ^ 2 * v / a ^ 2) / c) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ ha2_ne, one_mul]
  rw [hsub', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro v hv
  have hs_div : 0 ≤ s / a ^ 2 := div_nonneg hs (sq_nonneg a)
  rw [Set.uIcc_of_le hs_div] at hv
  dsimp only
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_div_cancel_left₀ v ha2_ne]
  have ha3 : a ^ 2 * a * (a ^ 3)⁻¹ = 1 := by
    have hpow : a ^ 2 * a = a ^ 3 := by ring
    rw [hpow, mul_inv_cancel₀ ha3_ne]
  linear_combination (Real.sqrt v * b v / c) * ha3

theorem scaled_radialA_cumulative
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c a s : ℝ) (hc : 0 < c) (ha : 0 < a) (hs : 0 < s) :
    KerRealRadialSolve1027.radialA
      (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c) s =
      (∫ v in (0 : ℝ)..(s / a ^ 2), Real.sqrt v * b v) /
        (4 * c * s * Real.sqrt s) := by
  have _hint_t :
      IntervalIntegrable (fun t : ℝ => Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c))
        volume (0 : ℝ) s :=
    intervalIntegrable_sqrt_mul_scaled_profile b hb c a s
  have _hint_v :
      IntervalIntegrable (fun v : ℝ => Real.sqrt v * b v) volume (0 : ℝ) (s / a ^ 2) :=
    intervalIntegrable_sqrt_mul_profile b hb a s
  have hmass :
      4 * s * Real.sqrt s *
        KerRealRadialSolve1027.radialA (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c) s =
      (∫ v in (0 : ℝ)..(s / a ^ 2), Real.sqrt v * b v) / c :=
    (scaled_radialA_sqrt_mass_eq b hb c a s hs.le).symm.trans
      (scaled_sqrt_mass_change_of_variables b c a s ha hs.le)
  have hdenom : 4 * c * s * Real.sqrt s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc.ne') hs.ne')
      (Real.sqrt_pos.mpr hs).ne'
  rw [eq_div_iff hdenom]
  have hmass_c := congrArg (fun x : ℝ => x * c) hmass
  dsimp only at hmass_c
  rw [div_mul_cancel₀ _ hc.ne'] at hmass_c
  linear_combination hmass_c
end KerRealScaledRadialCumulative1062
