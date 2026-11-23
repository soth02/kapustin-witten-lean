import Potential459
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace KWHGrad609
open KWP7Ball459

/-- 592 E7 (translation + scaling, flux-free): the ball integral over B(a,t) is t^3 times the
unit-ball integral of y -> v (a + t y). No regularity of v is needed (Bochner totalization
is transported by measure-preserving maps). -/
theorem e7_ball_rescale (v : Space → ℝ) (a : Space) (t : ℝ) (ht : 0 < t) :
    ∫ x in Metric.ball a t, v x = t ^ 3 * ∫ y in Metric.ball (0 : Space) 1, v (a + t • y) := by
  have hs := Measure.setIntegral_comp_smul_of_pos volume (fun x => v (a + x))
    (Metric.ball (0 : Space) 1) ht
  rw [finrank_euclideanSpace_fin, _root_.smul_ball ht.ne', smul_zero, Real.norm_eq_abs,
    abs_of_pos ht, mul_one] at hs
  have htr : ∫ x in Metric.ball (0 : Space) t, v (a + x) = ∫ x in Metric.ball a t, v x := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hpt : (Metric.ball (0 : Space) t).indicator (fun x => v (a + x)) =
        fun x => (Metric.ball a t).indicator v (a + x) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : Space) t
      · have hx' : a + x ∈ Metric.ball a t := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · have hx' : a + x ∉ Metric.ball a t := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx
        rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem hx']
    rw [hpt]
    exact integral_add_left_eq_self (fun x => (Metric.ball a t).indicator v x) a
  rw [hs, htr, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ht.ne'), one_mul]

#print axioms KWHGrad609.e7_ball_rescale

end KWHGrad609
