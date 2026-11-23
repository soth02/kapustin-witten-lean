import Family635

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Convolution
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

theorem eta_abs_le (ε : ℝ) (y : Space) : |eta ε y| ≤ 1 := by
  unfold eta
  have a1 := Real.smoothTransition.nonneg (‖y‖ / ε - 1)
  have a2 := Real.smoothTransition.le_one (‖y‖ / ε - 1)
  have b1 := Real.smoothTransition.nonneg (‖y‖ - 3)
  have b2 := Real.smoothTransition.le_one (‖y‖ - 3)
  rw [abs_le]; constructor <;> linarith

theorem dens_ne_zero {f : Space → ℝ} {t : Space} (h : dens f t ≠ 0) : ‖t‖ < 1 := by
  by_contra hc
  apply h
  rw [dens, indicator_of_not_mem]
  simpa using hc

theorem dens_bound {f : Space → ℝ} {M0 M2 : ℝ} (hd : BallData f 0 1 M0 M2) (t : Space) :
    ‖dens f t‖ ≤ M2 := by
  obtain ⟨U, _hU, _hBU, _hf, _hM0, hM2, _hb0, hb2⟩ := hd
  by_cases ht : t ∈ ball (0:Space) 1
  · rw [dens, indicator_of_mem ht]; exact hb2 t (ball_subset_closedBall ht)
  · rw [dens, indicator_of_not_mem ht]; simpa using hM2

theorem newton_eq_dens (f : Space → ℝ) (y : Space) :
    newton f y = -∫ t, dens f t / (4 * Real.pi * ‖y - t‖) := by
  unfold newton
  congr 1
  rw [← integral_indicator measurableSet_ball]
  congr 1
  funext t
  by_cases ht : t ∈ ball (0:Space) 1 <;> simp [dens, ht]

theorem F_eq (f : Space → ℝ) (ε : ℝ) (y : Space) :
    F f ε y = -∫ t, dens f t * phi ε (y - t) := by
  simp [F, convolution_def]

/-- S3 = binder `h3`: the truncated potentials converge pointwise near 0 to `newton f`. -/
theorem binder_h3 {f : Space → ℝ} {M0 M2 : ℝ} (hd : BallData f 0 1 M0 M2) :
    ∀ᶠ y in 𝓝 (0:Space), Tendsto (fun ε => F f ε y) (𝓝[>] (0:ℝ)) (𝓝 (newton f y)) := by
  filter_upwards [ball_mem_nhds (0:Space) one_pos] with y hy
  rw [mem_ball, dist_zero_right] at hy
  simp only [F_eq, newton_eq_dens]
  apply Tendsto.neg
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)
  have hGm : AEStronglyMeasurable (dens f) volume := (dens_integrable hd).aestronglyMeasurable
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => M2 * ((4 * Real.pi)⁻¹ * k1 3 (t - y)))
  · filter_upwards [hsmall] with ε hε
    exact hGm.mul ((phi_contDiff hε.1 (by linarith [hε.2])).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [hsmall] with ε hε
    refine Eventually.of_forall fun t => ?_
    by_cases h0 : dens f t = 0
    · rw [h0, zero_mul, norm_zero]
      obtain ⟨U, _, _, _, _, hM2, _⟩ := hd
      exact mul_nonneg hM2 (mul_nonneg (by positivity) (k1_nonneg _ _))
    · have ht := dens_ne_zero h0
      have hlt : ‖t - y‖ < 3 := by
        have := norm_sub_le t y; linarith
      have hk : k1 3 (t - y) = ‖y - t‖⁻¹ := by
        rw [norm_sub_rev] at hlt; simp only [k1, norm_sub_rev t y, hlt, if_true]
      rw [hk, norm_mul]
      refine mul_le_mul (dens_bound hd t) ?_ (norm_nonneg _) (by
        obtain ⟨U, _, _, _, _, hM2, _⟩ := hd; exact hM2)
      rw [phi, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * Real.pi * ‖y - t‖), div_eq_mul_inv,
        mul_inv, ← mul_assoc]
      have e := eta_abs_le ε (y - t)
      have hp : (0:ℝ) ≤ (4 * Real.pi)⁻¹ := by positivity
      have hq : (0:ℝ) ≤ ‖y - t‖⁻¹ := by positivity
      calc |eta ε (y - t)| * (4 * Real.pi)⁻¹ * ‖y - t‖⁻¹
          ≤ 1 * (4 * Real.pi)⁻¹ * ‖y - t‖⁻¹ := by gcongr
        _ = (4 * Real.pi)⁻¹ * ‖y - t‖⁻¹ := by ring
  · exact ((k1_integrable (by norm_num : (0:ℝ) < 3)).comp_sub_right y).const_mul _ |>.const_mul _
  · refine Eventually.of_forall fun t => ?_
    apply tendsto_const_nhds.congr'
    by_cases h0 : dens f t = 0
    · exact Eventually.of_forall fun ε => by simp [h0]
    · have ht := dens_ne_zero h0
      by_cases hw : y - t = 0
      · exact Eventually.of_forall fun ε => by simp [phi, hw]
      · have hpos : 0 < ‖y - t‖ := norm_pos_iff.2 hw
        have hle : ‖y - t‖ ≤ 3 := by have := norm_sub_le y t; linarith
        filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < ‖y - t‖ / 2 by positivity)] with ε hε
        rw [phi, eta_eq_one hε.1 (by linarith [hε.2]) hle, mul_one_div]

end KWNewtonCutoff635
