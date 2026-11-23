import KerRealScaledRadialCumulative1062
import KerRealPoissonProfile1050
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealRadialAverageTail1065

/-- Explicit compact-interval integrability of `v ↦ √v * b v` on any real interval `u..w`
for globally smooth `b : ℝ → ℝ`. -/
theorem intervalIntegrable_sqrt_mul_profile_interval
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (u w : ℝ) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt v * b v) volume u w :=
  (Real.continuous_sqrt.mul hb.continuous).intervalIntegrable u w

/-- Positivity of the denominator `4 * c * s * √s` for `0 < c` and `0 < s`. -/
theorem pos_four_mul_c_mul_s_mul_sqrt_s
    (c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    0 < 4 * c * s * Real.sqrt s :=
  mul_pos (mul_pos (mul_pos (by norm_num) hc) hs) (Real.sqrt_pos.mpr hs)

/-- Nonnegativity `0 ≤ M(x)` of the cumulative weighted mass `M(x) = ∫ v in 0..x, √v * b v`
for `0 ≤ x` when `b` is nonnegative on `[0, ∞)`. -/
theorem cumulative_mass_nonneg
    (b : ℝ → ℝ) (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t)
    (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ ∫ v in (0 : ℝ)..x, Real.sqrt v * b v := by
  apply intervalIntegral.integral_nonneg hx
  intro v hv
  exact mul_nonneg (Real.sqrt_nonneg v) (hnonneg v hv.1)

/-- First discriminator (tail saturation of the cumulative mass `M(x) = J` for `1 ≤ x`):
splitting `0..x` at `1` via `intervalIntegral.integral_add_adjacent_intervals` and using
`b v = 0` on `1..x` shows `∫ v in 0..x, √v * b v = ∫ v in 0..1, √v * b v`. -/
theorem cumulative_mass_tail_eq
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hright : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (x : ℝ) (hx : 1 ≤ x) :
    (∫ v in (0 : ℝ)..x, Real.sqrt v * b v) =
      ∫ v in (0 : ℝ)..1, Real.sqrt v * b v := by
  have hzero_tail : (∫ v in (1 : ℝ)..x, Real.sqrt v * b v) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) ?_]
    · exact intervalIntegral.integral_zero
    · intro v hv
      rw [Set.uIcc_of_le hx] at hv
      simp [hright v hv.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sqrt_mul_profile_interval b hb 0 1)
    (intervalIntegrable_sqrt_mul_profile_interval b hb 1 x),
    hzero_tail, add_zero]

/-- Cumulative-mass upper bound `M(x) ≤ J` for all `0 ≤ x`:
for `0 ≤ x ≤ 1`, `J - M(x) = ∫ v in x..1, √v * b v ≥ 0` by adjacent-interval splitting and
nonnegativity of `√v * b v` on `[x, 1] ⊆ [0, ∞)`; for `1 ≤ x`, `M(x) = J` by `cumulative_mass_tail_eq`. -/
theorem cumulative_mass_le_unit
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t)
    (hright : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ v in (0 : ℝ)..x, Real.sqrt v * b v) ≤
      ∫ v in (0 : ℝ)..1, Real.sqrt v * b v := by
  rcases le_total x 1 with hx1 | hx1
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sqrt_mul_profile_interval b hb 0 x)
      (intervalIntegrable_sqrt_mul_profile_interval b hb x 1)
    have hrem_nonneg : 0 ≤ ∫ v in x..1, Real.sqrt v * b v := by
      apply intervalIntegral.integral_nonneg hx1
      intro v hv
      exact mul_nonneg (Real.sqrt_nonneg v) (hnonneg v (hx.trans hv.1))
    linarith
  · exact (cumulative_mass_tail_eq b hb hright x hx1).le

theorem radial_average_mass_envelope
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t)
    (hzero : 0 < b 0) (hright : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c a s : ℝ) (hc : 0 < c) (ha : 0 < a) (hs : 0 < s) :
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let A : ℝ := KerRealRadialSolve1027.radialA
      (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c) s
    0 ≤ A ∧ A ≤ J / (4 * c * s * Real.sqrt s) ∧
      (a ^ 2 ≤ s → A = J / (4 * c * s * Real.sqrt s)) := by
  dsimp only
  have _hb0 : 0 < b 0 := hzero
  have _hint_x :
      IntervalIntegrable (fun v : ℝ => Real.sqrt v * b v) volume (0 : ℝ) (s / a ^ 2) :=
    KerRealScaledRadialCumulative1062.intervalIntegrable_sqrt_mul_profile b hb a s
  have _hint_unit :
      IntervalIntegrable (fun v : ℝ => Real.sqrt v * b v) volume (0 : ℝ) 1 :=
    intervalIntegrable_sqrt_mul_profile_interval b hb 0 1
  have hcum :=
    KerRealScaledRadialCumulative1062.scaled_radialA_cumulative b hb c a s hc ha hs
  have hdenom : 0 < 4 * c * s * Real.sqrt s :=
    pos_four_mul_c_mul_s_mul_sqrt_s c s hc hs
  have hx_nonneg : 0 ≤ s / a ^ 2 := div_nonneg hs.le (sq_nonneg a)
  rw [hcum]
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (cumulative_mass_nonneg b hnonneg (s / a ^ 2) hx_nonneg) hdenom.le
  · exact div_le_div_of_nonneg_right
      (cumulative_mass_le_unit b hb hnonneg hright (s / a ^ 2) hx_nonneg) hdenom.le
  · intro has
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
    have hx_ge_one : 1 ≤ s / a ^ 2 := (one_le_div ha2_pos).mpr has
    rw [cumulative_mass_tail_eq b hb hright (s / a ^ 2) hx_ge_one]
end KerRealRadialAverageTail1065
