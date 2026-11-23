import S4c635

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Convolution
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

theorem precompR_lsmul (a : ℝ) (L : Space →L[ℝ] ℝ) :
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR Space) a L = a • L := by
  ext v
  simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, ContinuousLinearMap.coe_smul', Pi.smul_apply]

set_option synthInstance.maxHeartbeats 200000 in
/-- S4d (1): pointwise difference bound, for `0 < ε ≤ 1` and `‖y‖ < 3`. -/
theorem fderiv_phi_sub_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Space, ‖y‖ ≤ 2 * ε →
      ‖fderiv ℝ (phi ε) y‖ ≤ C * (‖y‖ ^ 2)⁻¹)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : Space} (h3 : ‖y‖ < 3) :
    ‖fderiv ℝ (phi ε) y - K' y‖ ≤ (C + (4 * Real.pi)⁻¹) * k2 (3 * ε) y := by
  by_cases h2 : 2 * ε < ‖y‖
  · rw [fderiv_phi_annulus hε h2 h3, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (by unfold k2; split_ifs <;> positivity)
  · push_neg at h2
    have hk : k2 (3 * ε) y = (‖y‖ ^ 2)⁻¹ := by
      simp only [k2]; rw [if_pos (by linarith)]
    rw [hk]
    refine (norm_sub_le _ _).trans ?_
    have hK : ‖K' y‖ ≤ (4 * Real.pi)⁻¹ * (‖y‖ ^ 2)⁻¹ := by
      rw [K', norm_neg]
      refine (norm_smul_le ((4 * Real.pi * ‖y‖ ^ 3)⁻¹) (innerSL ℝ y)).trans ?_
      rw [innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases eq_or_lt_of_le (norm_nonneg y) with h0 | h0
      · rw [← h0]; simp
      · apply le_of_eq; field_simp; ring
    have := hC ε hε hε1 y h2
    rw [add_mul]; linarith

theorem k2_mono_integral {R : ℝ} (hR : 0 < R) (x : Space) :
    ∫ t, k2 R (t - x) = 3 * (volume : Measure Space).real (ball 0 1) * R := by
  rw [integral_sub_right_eq_self (fun t => k2 R t) x, integral_k2 hR]

set_option synthInstance.maxHeartbeats 200000 in
/-- S4d (2) = binder `h1`: uniform convergence of the truncated derivatives near 0. -/
theorem binder_h1 : BinderH1Prop := by
  intro f M0 M2 hd
  have hM2 : 0 ≤ M2 := by obtain ⟨U, _, _, _, _, h, _⟩ := hd; exact h
  obtain ⟨C, hC0, hC⟩ := transitionBound
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro δ hδ
  set A := M2 * (C + (4 * Real.pi)⁻¹) * (3 * (volume : Measure Space).real (ball 0 1) * 3) + 1
    with hA
  have hA0 : 0 < A := by
    have := vol_ball_pos; rw [hA]; positivity
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo (0:ℝ) (min 1 (δ / A)) :=
    Ioo_mem_nhdsGT (lt_min one_pos (div_pos hδ hA0))
  filter_upwards [hsmall.prod_mk (ball_mem_nhds (0:Space) one_pos)] with n hn
  obtain ⟨⟨hε, hεm⟩, hx⟩ := hn
  set ε := n.1
  set x := n.2
  have hε1 : ε ≤ 1 := (lt_of_lt_of_le hεm (min_le_left _ _)).le
  have hεδ : ε < δ / A := lt_of_lt_of_le hεm (min_le_right _ _)
  rw [dist_zero_right] at hx
  -- integrands
  set u : Space → Space →L[ℝ] ℝ := fun t => dens f t • fderiv ℝ (phi ε) (x - t)
  set w : Space → Space →L[ℝ] ℝ := fun t => dens f t • K' (x - t)
  have hG : AEStronglyMeasurable (dens f) volume := (dens_integrable hd).aestronglyMeasurable
  have hcd : Continuous (fderiv ℝ (phi ε)) :=
    (phi_contDiff hε (by linarith)).continuous_fderiv le_rfl
  obtain ⟨Cb, hCb⟩ := hcd.bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) (phi_hasCompactSupport hε (by linarith)))
  have hu : Integrable u := by
    refine ((dens_integrable hd).norm.mul_const Cb).mono'
      (hG.smul (hcd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun t => ?_
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hCb _) (norm_nonneg _))
  have hdiff : ∀ t, ‖u t - w t‖ ≤ M2 * (C + (4 * Real.pi)⁻¹) * k2 (3 * ε) (t - x) := by
    intro t
    simp only [u, w, ← smul_sub]
    refine (norm_smul_le _ _).trans ?_
    by_cases h0 : dens f t = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hM2 (by positivity)) (by unfold k2; split_ifs <;> positivity)
    · have ht := dens_ne_zero h0
      have h3 : ‖x - t‖ < 3 := by have := norm_sub_le x t; linarith
      rw [mul_assoc, show k2 (3 * ε) (t - x) = k2 (3 * ε) (x - t) by simp only [k2, norm_sub_rev]]
      exact mul_le_mul (dens_bound hd t) (fderiv_phi_sub_le hC0 hC hε hε1 h3) (norm_nonneg _) hM2
  have hkint : Integrable (fun t => M2 * (C + (4 * Real.pi)⁻¹) * k2 (3 * ε) (t - x)) :=
    ((k2_integrable (by linarith : (0:ℝ) < 3 * ε)).comp_sub_right x).const_mul _
  have hw : Integrable w := by
    have hKm : Measurable K' := by
      unfold K'
      exact ((((measurable_norm.pow_const 3).const_mul (4 * Real.pi)).inv).smul
        (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).continuous.measurable).neg
    have hmeas : AEStronglyMeasurable (fun t => u t - w t) volume :=
      hu.aestronglyMeasurable.sub
        (hG.smul (hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    have hdi : Integrable (fun t => u t - w t) := hkint.mono' hmeas (Eventually.of_forall hdiff)
    exact (hu.sub hdi).congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply, sub_sub_cancel])
  have heq : g' f x - F' f ε x = ∫ t, (u t - w t) := by
    simp only [g', F', convolution_def, precompR_lsmul, u, w]
    rw [integral_sub hu hw]
    abel
  rw [dist_eq_norm, heq]
  refine (norm_integral_le_of_norm_le hkint (Eventually.of_forall hdiff)).trans_lt ?_
  rw [integral_const_mul, k2_mono_integral (by linarith) x]
  have hB : M2 * (C + (4 * Real.pi)⁻¹) * (3 * (volume : Measure Space).real (ball 0 1) * 3) < A := by
    rw [hA]; linarith
  have hB0 : 0 ≤ M2 * (C + (4 * Real.pi)⁻¹) * (3 * (volume : Measure Space).real (ball 0 1) * 3) := by
    have := vol_ball_pos; positivity
  calc M2 * (C + (4 * Real.pi)⁻¹) * (3 * (volume : Measure Space).real (ball 0 1) * (3 * ε))
      = M2 * (C + (4 * Real.pi)⁻¹) * (3 * (volume : Measure Space).real (ball 0 1) * 3) * ε := by ring
    _ ≤ A * ε := by gcongr
    _ < A * (δ / A) := by gcongr
    _ = δ := by field_simp

end KWNewtonCutoff635
