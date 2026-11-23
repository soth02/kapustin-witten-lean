import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Input2HchartInjImage489
namespace ChartImage1437

theorem forward {r b t : ℝ} (hr : 0 < r) (hr1 : r < 1) (hb : b ^ 2 < 1)
    (ht : -Real.pi < t) (ht1 : t < Real.pi) :
    (r * Real.sqrt (1-b^2) * Real.cos t)^2 +
      (r * Real.sqrt (1-b^2) * Real.sin t)^2 + (r*b)^2 < 1 ∧
    ¬ (r * Real.sqrt (1-b^2) * Real.sin t = 0 ∧
      r * Real.sqrt (1-b^2) * Real.cos t ≤ 0) := by
  have hq : 0 < Real.sqrt (1-b^2) := Real.sqrt_pos.2 (by linarith)
  have hq2 := Real.sq_sqrt (show 0 ≤ 1-b^2 by linarith)
  have hc := Real.cos_sq_add_sin_sq t
  have hid : (r * Real.sqrt (1-b^2) * Real.cos t)^2 +
      (r * Real.sqrt (1-b^2) * Real.sin t)^2 + (r*b)^2 = r^2 := by
    calc
      _ = r^2 * ((Real.sqrt (1-b^2))^2 * (Real.cos t ^ 2 + Real.sin t ^ 2) + b^2) := by ring
      _ = r^2 := by rw [hc, hq2]; ring
  constructor
  · rw [hid]; nlinarith
  · rintro ⟨hs, hx⟩
    have hs' : Real.sin t = 0 := (mul_eq_zero.mp hs).resolve_left (ne_of_gt (mul_pos hr hq))
    have ht0 := (Real.sin_eq_zero_iff_of_lt_of_lt ht ht1).mp hs'
    subst t
    simp only [Real.cos_zero, mul_one] at hx
    exact (not_le_of_gt (mul_pos hr hq)) hx

theorem inverse {a c d : ℝ} (hball : a^2+c^2+d^2 < 1)
    (hcut : ¬ (c = 0 ∧ a ≤ 0)) :
    ∃ r b t : ℝ, (0 < r ∧ r < 1 ∧ b^2 < 1 ∧ -Real.pi < t ∧ t < Real.pi) ∧
      r * Real.sqrt (1-b^2) * Real.cos t = a ∧
      r * Real.sqrt (1-b^2) * Real.sin t = c ∧ r*b = d := by
  let z : ℂ := ⟨a,c⟩
  have hz : z ≠ 0 := by
    intro h
    have ha : a = 0 := congrArg Complex.re h
    have hc : c = 0 := congrArg Complex.im h
    exact hcut ⟨hc, ha.le⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp2 : ‖z‖^2 = a^2+c^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [z, pow_two]
  let r := Real.sqrt (a^2+c^2+d^2)
  have hsum : 0 < a^2+c^2+d^2 := by nlinarith [sq_nonneg d]
  have hr : 0 < r := Real.sqrt_pos.2 hsum
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr2 : r^2 = a^2+c^2+d^2 := Real.sq_sqrt hsum.le
  have hr1 : r < 1 := by nlinarith
  have hb : (d/r)^2 < 1 := by
    rw [div_pow]
    apply (div_lt_one (sq_pos_of_pos hr)).2
    nlinarith [sq_pos_of_pos hp]
  have ht : z.arg < Real.pi := by
    apply lt_of_le_of_ne (Complex.arg_le_pi z)
    intro he
    have hh := Complex.arg_eq_pi_iff.mp he
    exact hcut ⟨hh.2, hh.1.le⟩
  have hq : Real.sqrt (1-(d/r)^2) = ‖z‖/r := by
    have hid : 1-(d/r)^2 = (‖z‖/r)^2 := by
      field_simp [hr0]
      nlinarith [hp2, hr2]
    rw [hid, Real.sqrt_sq (le_of_lt (div_pos hp hr))]
  refine ⟨r, d/r, z.arg, ⟨hr, hr1, hb, Complex.neg_pi_lt_arg z, ht⟩, ?_, ?_, ?_⟩
  · rw [hq, Complex.cos_arg hz]
    change r * (‖z‖/r) * (a/‖z‖) = a
    field_simp [hr0, ne_of_gt hp]
  · rw [hq, Complex.sin_arg]
    change r * (‖z‖/r) * (c/‖z‖) = c
    field_simp [hr0, ne_of_gt hp]
  · field_simp [hr0]

end ChartImage1437

private theorem radius_sq (r b t : ℝ) (hb : b ^ 2 < 1) :
    (r * Real.sqrt (1-b^2) * Real.cos t)^2 +
      (r * Real.sqrt (1-b^2) * Real.sin t)^2 + (r*b)^2 = r^2 := by
  calc
    _ = r^2 * ((Real.sqrt (1-b^2))^2 * (Real.cos t ^ 2 + Real.sin t ^ 2) + b^2) := by ring
    _ = r^2 := by rw [Real.cos_sq_add_sin_sq, Real.sq_sqrt (by linarith : 0 ≤ 1-b^2)]; ring

theorem cone_chart_injOn :
    Set.InjOn (fun y : Fin 3 → ℝ => ![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
        y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1])
      {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi} := by
  intro y hy z hz he
  rcases hy with ⟨hy0, _, hyb, hyt, hyt'⟩
  rcases hz with ⟨hz0, _, hzb, hzt, hzt'⟩
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  change y 0 * Real.sqrt (1-y 1^2) * Real.cos (y 2) = z 0 * Real.sqrt (1-z 1^2) * Real.cos (z 2) at h0
  change y 0 * Real.sqrt (1-y 1^2) * Real.sin (y 2) = z 0 * Real.sqrt (1-z 1^2) * Real.sin (z 2) at h1
  change y 0 * y 1 = z 0 * z 1 at h2
  have hs : (y 0)^2 = (z 0)^2 := by
    rw [← radius_sq (y 0) (y 1) (y 2) hyb, ← radius_sq (z 0) (z 1) (z 2) hzb, h0, h1, h2]
  have hr : y 0 = z 0 := by nlinarith
  have hb : y 1 = z 1 := by rw [hr] at h2; exact mul_left_cancel₀ (ne_of_gt hz0) h2
  have hq : 0 < z 0 * Real.sqrt (1 - z 1 ^ 2) := mul_pos hz0 (Real.sqrt_pos.2 (by linarith))
  rw [hr, hb] at h0 h1
  have hc := mul_left_cancel₀ (ne_of_gt hq) h0
  have hsin := mul_left_cancel₀ (ne_of_gt hq) h1
  have ht : y 2 = z 2 := by
    rw [← Complex.arg_cos_add_sin_mul_I ⟨hyt, hyt'.le⟩,
      ← Complex.arg_cos_add_sin_mul_I ⟨hzt, hzt'.le⟩,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsin]
  funext i
  fin_cases i
  · exact hr
  · exact hb
  · exact ht

theorem cone_chart_image :
    (fun y : Fin 3 → ℝ => ![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
        y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1]) ''
      {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi} =
    {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 ∧ ¬ (x 1 = 0 ∧ x 0 ≤ 0)} := by
  ext x
  constructor
  · rintro ⟨y, ⟨hr, hr1, hb, ht, ht1⟩, rfl⟩
    exact ChartImage1437.forward hr hr1 hb ht ht1
  · rintro ⟨hball, hcut⟩
    obtain ⟨r,b,t,hy,ha,hc,hd⟩ := ChartImage1437.inverse hball hcut
    refine ⟨![r,b,t], hy, ?_⟩
    funext i
    fin_cases i <;> simp_all

end Input2HchartInjImage489
