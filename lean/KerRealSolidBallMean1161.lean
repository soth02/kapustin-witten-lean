import OriginalBinder1157
import KerRealCoordinateTraceBridge1159
import RadialDerivative1159
import KerRealWeightedRadialIdentity1159

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology Pointwise
namespace KerRealSolidBallMean1161
open BallMeanBinding1157

theorem weightedTrace_nonneg (g : E → ℝ) (U : Set E) (a : E) (R t : ℝ)
    (hRU : Metric.closedBall a R ⊆ U) (ht : |t| ≤ R)
    (hlap : ∀ x ∈ U, 0 ≤ trace g x) : 0 ≤ weightedTrace g a t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
  have hn : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  have hw : 0 ≤ (1 - ‖v‖ ^ 2) / 2 := by nlinarith [norm_nonneg v]
  exact mul_nonneg hw (hlap _ (hRU
    (KerRealBallRadialDerivative1159.radial_image_closed a R t ht v
      (Metric.ball_subset_closedBall hv))))

/-- The scalar calculus step; its trace sign is derived from the original hypothesis below. -/
theorem avgNumerator_mono (g : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) g U)
    (a : E) (R r : ℝ) (hR : 0 < R) (hRU : Metric.closedBall a R ⊆ U)
    (hr : 0 < r) (hrR : r < R) (hlap : ∀ x ∈ U, 0 ≤ trace g x) :
    avgNumerator g a 0 ≤ avgNumerator g a r := by
  have hd (t : ℝ) (ht : t ∈ Ioo (-R) R) :=
    KerRealBallRadialDerivative1159.ball_radial_derivative1159 g U hU
      (hg.of_le (by norm_num)) a R hR hRU t ht
  have hc : ContinuousOn (avgNumerator g a) (Icc 0 r) := by
    intro t ht
    exact (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hm : MonotoneOn (avgNumerator g a) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv,
        KerRealWeightedRadialIdentity1159.weighted_radial_identity1159
          g U hU hg a R hR hRU t ⟨ht.1, by linarith [ht.2]⟩]
      exact mul_nonneg ht.1.le (weightedTrace_nonneg g U a R t hRU
        (by rw [abs_of_pos ht.1]; linarith [ht.2]) hlap)
  exact hm ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le

theorem avgNumerator_zero (g : E → ℝ) (a : E) :
    avgNumerator g a 0 = (volume (Metric.ball (0 : E) 1)).toReal * g a := by
  simp [avgNumerator, Measure.real]

/-- The larger closed ball provides a neighborhood of the entire radius interval. -/
theorem original_closedBall (z : P) (hz : z ∈ H) :
    Metric.closedBall (e.symm z) (3 * z 2 / 4) ⊆ e ⁻¹' H := by
  intro x hx
  have hz0 : 0 < z 2 := hz
  have hR : 0 ≤ 3 * z 2 / 4 := by positivity
  have hn : ‖x - e.symm z‖ ≤ 3 * z 2 / 4 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hs : ∑ j : Fin 3, (e x j - z j)^2 ≤ (3 * z 2 / 4)^2 := by
    rw [← norm_sq_coordinates]
    simpa only [e.symm_apply_apply] using (sq_le_sq₀ (norm_nonneg _) hR).mpr hn
  have hc : (e x 2 - z 2)^2 ≤ ∑ j : Fin 3, (e x j - z j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (e x j - z j)) (Finset.mem_univ 2)
  change 0 < e x 2
  nlinarith

theorem translated_ball_integral (g : E → ℝ) (a : E) (r : ℝ) :
    (∫ v in Metric.ball (0 : E) r, g (a + v)) = ∫ x in Metric.ball a r, g x := by
  have hp : (fun v : E => a + v) ⁻¹' Metric.ball a r = Metric.ball (0 : E) r := by
    ext v
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have hm := (measurePreserving_add_left (volume : Measure E) a).restrict_preimage
    (measurableSet_ball : MeasurableSet (Metric.ball a r))
  rw [hp] at hm
  exact hm.integral_comp (Homeomorph.addLeft a).measurableEmbedding g

theorem avgNumerator_scaling (g : E → ℝ) (a : E) (r : ℝ) (hr : 0 < r) :
    r^3 * avgNumerator g a r = ∫ x in Metric.ball a r, g x := by
  have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure E)
    (fun v : E => g (a + v)) (Metric.ball (0 : E) 1) hr
  rw [smul_unitBall hr.ne', Real.norm_eq_abs, abs_of_pos hr] at hs
  have hf : Module.finrank ℝ E = 3 := by simp [E]
  rw [hf, smul_eq_mul, translated_ball_integral] at hs
  change avgNumerator g a r = (r^3)⁻¹ * _ at hs
  rw [hs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'), one_mul]

theorem original_solid_ball_mean1161 : BallMeanBinding1157.OriginalMeanTarget := by
  intro h hh hlap z hz r hr hry
  change ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h H at hh
  change ∀ z ∈ H, 0 ≤ lap h z at hlap
  change z ∈ H at hz
  let g : E → ℝ := fun x => h (e x)
  let U : Set E := e ⁻¹' H
  let a : E := e.symm z
  let R : ℝ := 3 * z 2 / 4
  have hz0 : 0 < z 2 := hz
  have hR : 0 < R := by dsimp [R]; positivity
  have hrR : r < R := by dsimp [R]; linarith
  have he : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun x : E => e x) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 2)).preimage he.continuous
  have hg : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) g U :=
    hh.comp he.contDiffOn (fun _ hx => hx)
  have hBU : Metric.closedBall a R ⊆ U := original_closedBall z hz
  have htr : ∀ x ∈ U, 0 ≤ trace g x := by
    intro x hx
    have hb := KerRealCoordinateTraceBridge1159.coordinate_trace_bridge1159 h hh (e x) hx
    simp only [e.symm_apply_apply] at hb
    exact hb.symm ▸ hlap (e x) hx
  have hm := avgNumerator_mono g U hU hg a R r hR hBU hr hrR htr
  rw [avgNumerator_zero] at hm
  have hs := mul_le_mul_of_nonneg_left hm (pow_nonneg hr.le 3)
  rw [avgNumerator_scaling g a r hr] at hs
  have hv : (volume (Metric.ball (0 : E) 1)).toReal = Real.pi * 4 / 3 := by
    rw [euc_volume]
    norm_num
    positivity
  rw [hv] at hs
  rw [← integral_transport h z r hr, qball_volume_real z r hr]
  have hga : g a = h z := by simp only [g, a, e.apply_symm_apply]
  rw [hga] at hs
  nlinarith [hs]

end KerRealSolidBallMean1161
