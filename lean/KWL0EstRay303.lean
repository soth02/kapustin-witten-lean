import KWL0EstPolar301
import Polar634
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology

namespace KWL0EstRay

abbrev Sp := EuclideanSpace ℝ (Fin 3)

/-- The coordinate sum is the derivative applied to the displacement. -/
theorem coord_sum (L : Sp →L[ℝ] ℝ) (v : Sp) :
    ∑ k : Fin 3, v k * L (EuclideanSpace.single k 1) = L v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, map_smul, smul_eq_mul]

/-- The literal integrand of `ray_rep`. -/
noncomputable def F (ψ : Sp → ℝ) (x : Sp) (y : Sp) : ℝ :=
  (∑ k : Fin 3, (x - y) k * fderiv ℝ ψ y (EuclideanSpace.single k 1)) /
    (4 * Real.pi * ‖x - y‖ ^ 3)

/-- One radius controls the support of `ψ` and of `fderiv ψ` around `x`. -/
theorem supp_radius (ψ : Sp → ℝ) (hc : HasCompactSupport ψ) (x : Sp) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y - x‖ → ψ y = 0 ∧ fderiv ℝ ψ y = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall x
  refine ⟨max R 0 + 1, by positivity, fun y hy => ?_⟩
  have hny : y ∉ tsupport ψ := by
    intro hm
    have := hR hm
    rw [mem_closedBall, dist_eq_norm] at this
    linarith [le_max_left R 0]
  exact ⟨image_eq_zero_of_nmem_tsupport hny,
    image_eq_zero_of_nmem_tsupport (fun hm => hny (tsupport_fderiv_subset ℝ hm))⟩

/-- Step (i): integrability via POLR P4. -/
theorem F_integrable (ψ : Sp → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (x : Sp) :
    Integrable (F ψ x) := by
  obtain ⟨R, -, hR⟩ := supp_radius ψ hc x
  have hcd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv le_rfl
  obtain ⟨C, hC⟩ := hcd.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  let g : Sp → ℝ := fun y => fderiv ℝ ψ y (x - y) / (4 * Real.pi * ‖x - y‖)
  have hg : AEStronglyMeasurable g volume := by
    have h1 : Continuous fun y => fderiv ℝ ψ y (x - y) :=
      hcd.clm_apply (continuous_const.sub continuous_id)
    have h2 : Continuous fun y : Sp => 4 * Real.pi * ‖x - y‖ :=
      continuous_const.mul (continuous_const.sub continuous_id).norm
    exact (h1.measurable.div h2.measurable).aestronglyMeasurable
  have hM : ∀ y, |g y| ≤ C / (4 * Real.pi) := by
    intro y
    simp only [g]
    rcases eq_or_ne ‖x - y‖ 0 with h0 | h0
    · rw [h0, mul_zero, div_zero, abs_zero]
      exact div_nonneg (le_trans (norm_nonneg _) (hC x)) (by positivity)
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * Real.pi * ‖x - y‖),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have := (fderiv ℝ ψ y).le_opNorm (x - y)
      rw [Real.norm_eq_abs] at this
      calc |fderiv ℝ ψ y (x - y)| * (4 * Real.pi)
          ≤ ‖fderiv ℝ ψ y‖ * ‖x - y‖ * (4 * Real.pi) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ C * ‖x - y‖ * (4 * Real.pi) := by
            gcongr; exact hC y
        _ = C * (4 * Real.pi * ‖x - y‖) := by ring
  have hsupp : ∀ y, R ≤ ‖y - x‖ → g y = 0 := by
    intro y hy
    simp only [g, (hR y hy).2, ContinuousLinearMap.zero_apply, zero_div]
  have hP4 := (KWL0EstPolar.P4 x R (C / (4 * Real.pi)) g hg hM hsupp).2
  refine hP4.congr (Eventually.of_forall fun y => ?_)
  simp only [F, g, coord_sum]
  ring

/-- Step (iii): along a ray, `r² F = -(4π)⁻¹ · d/dr ψ(x + r ω)`. -/
theorem ray_identity (ψ : Sp → ℝ) (x : Sp) (ω : sphere (0 : Sp) 1) (r : ℝ) (hr : 0 < r) :
    r ^ 2 * F ψ x (x + r • (ω : Sp)) =
      -(4 * Real.pi)⁻¹ * fderiv ℝ ψ (x + r • (ω : Sp)) (ω : Sp) := by
  have hn : ‖r • (ω : Sp)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  simp only [F, coord_sum, sub_add_cancel_left, norm_neg, hn, map_neg, map_smul, smul_eq_mul]
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Step (iv): the radial integral along each ray, by FTC on `(0, ∞)`. -/
theorem ray_integral (ψ : Sp → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (x : Sp)
    (ω : sphere (0 : Sp) 1) :
    ∫ r in Ioi (0:ℝ), r ^ 2 * F ψ x (x + r • (ω : Sp)) = ψ x / (4 * Real.pi) := by
  obtain ⟨R, hR0, hR⟩ := supp_radius ψ hc x
  have hdiff : Differentiable ℝ ψ := hψ.differentiable le_rfl
  have hcd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv le_rfl
  set φ : ℝ → ℝ := fun r => ψ (x + r • (ω : Sp)) with hφ
  set φ' : ℝ → ℝ := fun r => fderiv ℝ ψ (x + r • (ω : Sp)) (ω : Sp) with hφ'
  have hline : Continuous fun r : ℝ => x + r • (ω : Sp) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hderiv : ∀ r, HasDerivAt φ (φ' r) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => x + r • (ω : Sp)) (ω : Sp) r := by
      simpa using ((hasDerivAt_id r).smul_const (ω : Sp)).const_add x
    have := (hdiff (x + r • (ω : Sp))).hasFDerivAt.comp_hasDerivAt r h1
    simpa [φ, φ'] using this
  have hnorm : ∀ r : ℝ, ‖(x + r • (ω : Sp)) - x‖ = |r| := by
    intro r
    rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs]
  have hφ'cs : HasCompactSupport φ' := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R) (fun r hr => ?_)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hr
    simp only [φ', (hR _ (by rw [hnorm]; exact hr.le)).2, ContinuousLinearMap.zero_apply]
  have hφ'c : Continuous φ' := (hcd.comp hline).clm_apply continuous_const
  have hint : IntegrableOn φ' (Ioi 0) := (hφ'c.integrable_of_hasCompactSupport hφ'cs).integrableOn
  have hlim : Tendsto φ atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    have : R ≤ ‖(x + r • (ω : Sp)) - x‖ := by
      rw [hnorm, abs_of_pos (lt_of_lt_of_le hR0 hr)]; exact hr
    exact ((hR _ this).1).symm
  have hcont : ContinuousWithinAt φ (Ici 0) 0 :=
    ((hdiff.continuous).comp hline).continuousWithinAt
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun r _ => hderiv r) hint hlim
  have h0 : φ 0 = ψ x := by simp [φ]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => ray_identity ψ x ω r hr),
    integral_const_mul, hFTC, h0]
  ring

/-- Step (v): the sphere mass is `4π`. -/
theorem sphere_mass : ((volume : Measure Sp).toSphere).real univ = 4 * Real.pi := by
  rw [measureReal_def, Measure.toSphere_apply_univ, ENNReal.toReal_mul,
    ← measureReal_def, KWL0EstPolar.vol_ball_one]
  simp [finrank_euclideanSpace_fin]
  ring

/-- **RAY planner theorem (kernel/011/RAY).** -/
theorem ray_rep (ψ : Sp → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (x : Sp) :
    Integrable (fun y => (∑ k : Fin 3, (x - y) k * fderiv ℝ ψ y (EuclideanSpace.single k 1)) /
      (4 * Real.pi * ‖x - y‖ ^ 3)) ∧
    ψ x = ∫ y, (∑ k : Fin 3, (x - y) k * fderiv ℝ ψ y (EuclideanSpace.single k 1)) /
      (4 * Real.pi * ‖x - y‖ ^ 3) := by
  have hI : Integrable (F ψ x) := F_integrable ψ hψ hc x
  refine ⟨hI, ?_⟩
  change ψ x = ∫ y, F ψ x y
  rw [Polar634.polar_integral_nonradial_translate (F ψ x) hI x]
  rw [integral_congr_ae (Eventually.of_forall fun ω => ray_integral ψ hψ hc x ω),
    integral_const, smul_eq_mul, sphere_mass]
  field_simp

end KWL0EstRay
