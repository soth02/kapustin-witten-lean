import KerRealRadialSolve1027
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import KerRealPoissonProfile1050
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealScaledWeightedMass1063

/-- Global continuity of the scaled profile `t ↦ (a^3)⁻¹ * b(t / a^2) / c` from `C^∞` regularity of `b`. -/
theorem continuous_scaled_profile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a : ℝ) :
    Continuous (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c) :=
  (continuous_const.mul (hb.continuous.comp (continuous_id.div_const (a ^ 2)))).div_const c

/-- Global continuity of the `√t`-weighted scaled profile `t ↦ √t * ((a^3)⁻¹ * b(t / a^2) / c)`. -/
theorem continuous_sqrt_mul_scaled_profile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a : ℝ) :
    Continuous (fun t : ℝ => Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) :=
  Real.continuous_sqrt.mul (continuous_scaled_profile b hb c a)

/-- Compact-interval integrability of the `√t`-weighted scaled profile on any interval `s₁..s₂`,
derived from smoothness of `b`. -/
theorem intervalIntegrable_sqrt_mul_scaled_profile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a s₁ s₂ : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c))
      volume s₁ s₂ :=
  (continuous_sqrt_mul_scaled_profile b hb c a).intervalIntegrable s₁ s₂

/-- Square-root scaling identity `√(a^2 * u) = a * √u` for `0 < a`. -/
theorem sqrt_sq_mul_of_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Real.sqrt (a ^ 2 * u) = a * Real.sqrt u := by
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha]

/-- Scale-factor cancellation `(a^3)⁻¹ * a * a^2 = 1` for `0 < a`. -/
theorem inv_cube_mul_mul_sq {a : ℝ} (ha : 0 < a) :
    (a ^ 3)⁻¹ * a * a ^ 2 = 1 := by
  have h3 : a * a ^ 2 = a ^ 3 := by ring
  rw [mul_assoc, h3, inv_mul_cancel₀ (pow_ne_zero 3 ha.ne')]

/-- Pointwise change-of-variables simplification at `t = a^2 * u` for `0 < a`. -/
theorem scaled_integrand_comp_sq_mul
    (b : ℝ → ℝ) (c a : ℝ) (ha : 0 < a) (u : ℝ) :
    a ^ 2 * (Real.sqrt (a ^ 2 * u) * ((a ^ 3)⁻¹ * b (a ^ 2 * u / a ^ 2) / c)) =
      Real.sqrt u * b u / c := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hdiv : a ^ 2 * u / a ^ 2 = u := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ ha2, one_mul]
  rw [sqrt_sq_mul_of_pos ha u, hdiv]
  calc
    a ^ 2 * (a * Real.sqrt u * ((a ^ 3)⁻¹ * b u / c)) =
        ((a ^ 3)⁻¹ * a * a ^ 2) * (Real.sqrt u * b u / c) := by ring
    _ = 1 * (Real.sqrt u * b u / c) := by rw [inv_cube_mul_mul_sq ha]
    _ = Real.sqrt u * b u / c := one_mul _

/-- Common scale-free weighted mass formula on `0..a^2` for `0 < a`:
`∫ t in 0..a^2, √t * ((a^3)⁻¹ * b(t / a^2) / c) = (∫ u in 0..1, √u * b(u)) / c`. -/
theorem scaled_profile_weighted_mass
    (b : ℝ → ℝ) (c a : ℝ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..a ^ 2, Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) =
      (∫ u in (0 : ℝ)..1, Real.sqrt u * b u) / c := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hcomp := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := a ^ 2)
    (fun t : ℝ => Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) ha2
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hscale :
      (∫ t in (0 : ℝ)..a ^ 2, Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) =
        a ^ 2 * ∫ u in (0 : ℝ)..1,
          Real.sqrt (a ^ 2 * u) * ((a ^ 3)⁻¹ * b (a ^ 2 * u / a ^ 2) / c) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha2, one_mul]
  rw [hscale, ← intervalIntegral.integral_const_mul]
  have hcongr :
      (∫ u in (0 : ℝ)..1,
        a ^ 2 * (Real.sqrt (a ^ 2 * u) * ((a ^ 3)⁻¹ * b (a ^ 2 * u / a ^ 2) / c))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt u * b u / c := by
    refine intervalIntegral.integral_congr fun u _hu => ?_
    exact scaled_integrand_comp_sq_mul b c a ha u
  rw [hcongr, intervalIntegral.integral_div]

/-- Right support of the scaled profile: for `0 < a` and `a^2 ≤ t`, `(a^3)⁻¹ * b(t / a^2) / c = 0`. -/
theorem scaled_profile_eq_zero_of_sq_le
    (b : ℝ → ℝ) (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c a t : ℝ) (ha : 0 < a) (ht : a ^ 2 ≤ t) :
    (a ^ 3)⁻¹ * b (t / a ^ 2) / c = 0 := by
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have h1 : 1 ≤ t / a ^ 2 := by
    have hmul : a ^ 2 * (a ^ 2)⁻¹ ≤ t * (a ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr ha2.le)
    rwa [mul_inv_cancel₀ ha2.ne', ← div_eq_mul_inv] at hmul
  rw [hsupp (t / a ^ 2) h1, mul_zero, zero_div]

/-- Extension of the weighted mass integral from `0..a^2` to `0..epsilon^2` for `0 < a ≤ epsilon`. -/
theorem scaled_profile_weighted_mass_up_to_sq
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon a : ℝ) (_hc : 0 < c) (ha : 0 < a) (hae : a ≤ epsilon) :
    (∫ t in (0 : ℝ)..epsilon ^ 2, Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) =
      (∫ u in (0 : ℝ)..1, Real.sqrt u * b u) / c := by
  have hae2 : a ^ 2 ≤ epsilon ^ 2 := by nlinarith
  have htail :
      (∫ t in (a ^ 2)..(epsilon ^ 2), Real.sqrt t * ((a ^ 3)⁻¹ * b (t / a ^ 2) / c)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) ?_]
    · exact intervalIntegral.integral_zero
    · intro t ht
      rw [Set.uIcc_of_le hae2] at ht
      dsimp only
      rw [scaled_profile_eq_zero_of_sq_le b hsupp c a t ha ht.1, mul_zero]
  have hab := intervalIntegrable_sqrt_mul_scaled_profile b hb c a 0 (a ^ 2)
  have hbc := intervalIntegrable_sqrt_mul_scaled_profile b hb c a (a ^ 2) (epsilon ^ 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hab hbc, htail, add_zero,
    scaled_profile_weighted_mass b c a ha]

theorem scaled_difference_weighted_mass_zero
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) :
    (∫ t in (0 : ℝ)..epsilon ^ 2, Real.sqrt t *
      (((epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) -
       ((delta ^ 3)⁻¹ * b (t / delta ^ 2) / c))) = 0 := by
  have hcongr :
      (∫ t in (0 : ℝ)..epsilon ^ 2, Real.sqrt t *
        (((epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) -
         ((delta ^ 3)⁻¹ * b (t / delta ^ 2) / c))) =
      ∫ t in (0 : ℝ)..epsilon ^ 2,
        (Real.sqrt t * ((epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) -
         Real.sqrt t * ((delta ^ 3)⁻¹ * b (t / delta ^ 2) / c)) := by
    refine intervalIntegral.integral_congr fun t _ht => ?_
    dsimp only
    exact mul_sub _ _ _
  have hie := intervalIntegrable_sqrt_mul_scaled_profile b hb c epsilon 0 (epsilon ^ 2)
  have hid := intervalIntegrable_sqrt_mul_scaled_profile b hb c delta 0 (epsilon ^ 2)
  rw [hcongr, intervalIntegral.integral_sub hie hid,
    scaled_profile_weighted_mass_up_to_sq b hb hsupp c epsilon epsilon hc he le_rfl,
    scaled_profile_weighted_mass_up_to_sq b hb hsupp c epsilon delta hc hd hde,
    sub_self]
end KerRealScaledWeightedMass1063
