import KWPoissonMass296
import CapTail168
import Reflection166

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PoissonTrace298
open PoissonC161 PoissonCapTail168 PoissonReflection166

/-- Mass one and cap locality identify the off-cap error with the full error.
    The cap has strict distance < delta; its closed complement includes equality. -/
theorem error_identity (xi x : E) (hx : ‖x‖ < 1) (delta : ℝ)
    (hlocal : ∀ w : S, w ∉ offCap xi delta → sign ((w : E) 2) = sign (xi 2)) :
    (∫ w in offCap xi delta, signedError xi x w ∂area) = hUnit x - sign (xi 2) := by
  have hk := (KWPoissonMass296.mass x hx).1
  have hm := (KWPoissonMass296.mass x hx).2
  calc
    _ = ∫ w : S, signedError xi x w ∂area :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
        simp only [signedError, hlocal w hw, sub_self, zero_mul])
    _ = ∫ w : S, (areaKernel x w * sign ((w : E) 2) -
        areaKernel x w * sign (xi 2)) ∂area := by
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by unfold signedError; ring
    _ = hUnit x - (∫ w : S, areaKernel x w ∂area) * sign (xi 2) := by
      rw [integral_sub (PoissonReflection166.signed_integrable x hx)
        (hk.mul_const (sign (xi 2))), integral_mul_const]
      rfl
    _ = hUnit x - sign (xi 2) := by rw [hm, one_mul]

/-- The full interior approach filter, not merely the radial approach. -/
theorem unit_trace (xi : E) (hxi : ‖xi‖ = 1) (hz : xi 2 ≠ 0) :
    Tendsto hUnit (nhdsWithin xi (Metric.ball 0 1)) (nhds (sign (xi 2))) := by
  obtain ⟨delta, _hd, hlocal, htail⟩ := off_equator_consumer xi hxi hz
  have he : (fun x => (∫ w in offCap xi delta, signedError xi x w ∂area) + sign (xi 2))
      =ᶠ[nhdsWithin xi (Metric.ball 0 1)] hUnit := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [error_identity xi x (by simpa using hx) delta hlocal, sub_add_cancel]
  have ht : Tendsto
      (fun x => (∫ w in offCap xi delta, signedError xi x w ∂area) + sign (xi 2))
      (nhdsWithin xi (Metric.ball 0 1)) (nhds (sign (xi 2))) := by
    simpa only [zero_add] using htail.add_const (sign (xi 2))
  exact ht.congr' he

/-- Positive-radius normalization preserves the exact open-ball approach filter. -/
theorem normalize_approach (a : ℝ) (c xi : E) (ha : 0 < a) :
    Tendsto (fun x : E => (1 / a) • (x - c))
      (nhdsWithin xi (Metric.ball c a))
      (nhdsWithin ((1 / a) • (xi - c)) (Metric.ball 0 1)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun x : E => (1 / a) • (x - c)) := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr ha), one_div_mul_eq_div]
    exact (div_lt_one ha).mpr (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)

theorem normalized_sphere (a : ℝ) (c xi : E) (ha : 0 < a)
    (hxi : xi ∈ Metric.sphere c a) : ‖(1 / a) • (xi - c)‖ = 1 := by
  have hd : ‖xi - c‖ = a := by simpa only [Metric.mem_sphere, dist_eq_norm] using hxi
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha), hd]
  exact one_div_mul_cancel (ne_of_gt ha)

theorem normalized_height (a : ℝ) (c xi : E) (hc : c 2 = 0) :
    ((1 / a) • (xi - c)) 2 = (1 / a) * xi 2 := by
  simp [hc]

theorem sign_positive_scale (r z : ℝ) (hr : 0 < r) : sign (r * z) = sign z := by
  by_cases hz : z < 0
  · simp [sign, hz, mul_neg_of_pos_of_neg hr hz]
  · by_cases hp : 0 < z
    · have hm := mul_pos hr hp
      simp [sign, hz, hp, hm, not_lt_of_ge hm.le]
    · have he : z = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hz)
      simp [he, sign]

/-- Literal sixth C1 clause for the identical accepted hScaled.
    No regularity, harmonicity or other C1 clause is asserted here. -/
theorem scaled_trace (a : ℝ) (c : E) (A : ℝ) (ha : 0 < a) (hc : c 2 = 0)
    (xi : E) (hxi : xi ∈ Metric.sphere c a) (hz : xi 2 ≠ 0) :
    Tendsto (hScaled a c A) (nhdsWithin xi (Metric.ball c a))
      (nhds (A * sign (xi 2))) := by
  have hn := normalized_sphere a c xi ha hxi
  have hheight : ((1 / a) • (xi - c)) 2 ≠ 0 := by
    rw [normalized_height a c xi hc]
    exact mul_ne_zero (ne_of_gt (one_div_pos.mpr ha)) hz
  have hs : sign (((1 / a) • (xi - c)) 2) = sign (xi 2) := by
    rw [normalized_height a c xi hc]
    exact sign_positive_scale _ _ (one_div_pos.mpr ha)
  have ht := (unit_trace _ hn hheight).comp (normalize_approach a c xi ha)
  simpa only [hs, hScaled, Function.comp_def] using ht.const_mul A

theorem sixth_C1_consumer (a : ℝ) (c : E) (A : ℝ)
    (ha : 0 < a) (hc : c 2 = 0) (_hA : 0 ≤ A) :
    ∀ xi ∈ Metric.sphere c a, xi 2 ≠ 0 →
      Tendsto (PoissonReflection166.hScaled a c A) (nhdsWithin xi (Metric.ball c a))
        (nhds (A * PoissonC161.sign (xi 2))) :=
  scaled_trace a c A ha hc

end PoissonTrace298
