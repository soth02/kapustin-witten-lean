import KerRealPompeiuDisk789
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealRadialCutoffSmooth218
open KerRealStep5RowA7PompeiuZeroDisk789
open scoped ContDiff

/-! Smooth radial cutoff field on the plane (target
KERNEL-P-SMOOTH-RADIAL-CUTOFF-FIELD-ON-THE-PLANE-Lean, planner contract 218/220).
The telescope below is the frozen STATEMENT.lean telescope, unchanged.
Off the centre the radius `‖ζ - a‖` is smooth (`ContDiffAt.norm`); at the centre
the field is eventually the constant `1` on the ball of radius `y / 2`, by the
plateau hypothesis `h1`. -/

theorem radial_cutoff_contDiff218 (η : ℝ → ℝ) (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1) (a y : ℝ) (hy : 0 < y) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => η (planeRadius a ζ / y)) := by
  rw [contDiff_iff_contDiffAt]
  intro ζ₀
  by_cases h : ζ₀ = (a : ℂ)
  · -- centre: the field equals the constant 1 on `ball a (y / 2)`
    subst h
    have hev : (fun ζ : ℂ => η (planeRadius a ζ / y)) =ᶠ[nhds (a : ℂ)]
        (fun _ : ℂ => (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (a : ℂ) (half_pos hy)] with ζ hζ
      have hr : planeRadius a ζ < y / 2 := by
        unfold planeRadius
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hζ
      have hle : planeRadius a ζ / y ≤ 1 / 2 := by
        rw [div_le_iff₀ hy]
        linarith
      exact h1 _ hle
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- off the centre: the radius is smooth, compose with η
    have hr : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => planeRadius a ζ) ζ₀ := by
      show ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => ‖ζ - (a : ℂ)‖) ζ₀
      exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr h)
    exact hη.contDiffAt.comp ζ₀ (hr.div_const y)

end KerRealRadialCutoffSmooth218
