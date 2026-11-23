import Reflection166
import Consumer166

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PoissonReflection166
open PoissonC161

theorem denominator_separation (x : E) (w : S) :
    1 - ‖x‖ ≤ ‖x - (w : E)‖ := by
  have hw : ‖(w : E)‖ = 1 := by simpa using w.property
  simpa only [hw, norm_sub_rev] using norm_sub_norm_le (w : E) x

theorem kernel_upper_order (x : E) (hx : ‖x‖ < 1) (hy : 0 ≤ x 2)
    (w : S) (hw : 0 ≤ (w : E) 2) : areaKernel x (sphereReflect w) ≤ areaKernel x w := by
  have hn : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd : 0 < ‖x - (w : E)‖ := lt_of_lt_of_le (by linarith) (denominator_separation x w)
  have hs := squared_distance_difference x w
  have hp : 0 ≤ 4 * x 2 * (w : E) 2 := mul_nonneg (mul_nonneg (by norm_num) hy) hw
  have hdist : ‖x - (w : E)‖ ≤ ‖x - (sphereReflect w : E)‖ := by
    nlinarith [norm_nonneg (x - (sphereReflect w : E))]
  exact div_le_div_of_nonneg_left hn (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hd 3))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 3)
      (mul_nonneg (by norm_num) Real.pi_pos.le))

theorem hUnit_nonneg (x : E) (hx : ‖x‖ < 1) (hy : 0 ≤ x 2) : 0 ≤ hUnit x := by
  rw [hemisphere_pairing x hx]
  apply integral_nonneg
  intro w
  change 0 ≤ if 0 < (w : E) 2 then areaKernel x w - areaKernel x (sphereReflect w) else 0
  split_ifs with hw
  · exact sub_nonneg.mpr (kernel_upper_order x hx hy w hw.le)
  · exact le_rfl

theorem scaled_argument_mem (a : ℝ) (c x : E) (ha : 0 < a)
    (hx : x ∈ Metric.ball c a) : ‖(1 / a) • (x - c)‖ < 1 := by
  have hdist : ‖x - c‖ < a := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha), one_div,
    ← div_eq_inv_mul]
  exact (div_lt_one ha).mpr hdist

theorem scaled_argument_reflect (a : ℝ) (c x : E) (hc : c 2 = 0) :
    (1 / a) • (reflect x - c) = reflect ((1 / a) • (x - c)) := by
  rw [reflect_smul]
  congr 1
  have he : reflect (x - c) = reflect x - reflect c := map_sub reflection x c
  rw [he, reflect_plane c hc]

theorem hScaled_odd (a : ℝ) (c : E) (A : ℝ) (hc : c 2 = 0) (x : E) :
    hScaled a c A (reflect x) = -hScaled a c A x := by
  simp only [hScaled, scaled_argument_reflect a c x hc, hUnit_odd, mul_neg]

theorem hScaled_plane (a : ℝ) (c : E) (A : ℝ) (hc : c 2 = 0)
    (x : E) (hx : x 2 = 0) : hScaled a c A x = 0 := by
  have hh : ((1 / a) • (x - c) : E) 2 = 0 := by simp [hc, hx]
  simp only [hScaled, hUnit_plane _ hh, mul_zero]

theorem hScaled_nonneg (a : ℝ) (c : E) (A : ℝ) (ha : 0 < a) (hc : c 2 = 0)
    (hA : 0 ≤ A) (x : E) (hx : x ∈ Metric.ball c a) (hy : 0 < x 2) :
    0 ≤ hScaled a c A x := by
  have hh : 0 ≤ ((1 / a) • (x - c) : E) 2 := by
    change 0 ≤ (1 / a) * (x 2 - c 2)
    rw [hc, sub_zero]
    exact mul_nonneg (one_div_pos.mpr ha).le hy.le
  exact mul_nonneg hA (hUnit_nonneg _ (scaled_argument_mem a c x ha hx) hh)

theorem reflection_sign_consumer (a : ℝ) (c : E) (A : ℝ)
    (ha : 0 < a) (hc : c 2 = 0) (hA : 0 ≤ A) :
    PoissonReflectionConsumer166.Rows a c (hScaled a c A) := by
  refine ⟨fun x _ => hScaled_odd a c A hc x,
    fun x _ hx => hScaled_plane a c A hc x hx, ?_⟩
  exact fun x hx hy => hScaled_nonneg a c A ha hc hA x hx hy

end PoissonReflection166
