import Inner650
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Inner650
noncomputable def grad (f : E → ℝ) (y : E) : E :=
  ∑ i : Fin 3, (fderiv ℝ f y (axis i)) • axis i
lemma inner_grad (f : E → ℝ) (y v : E) :
    inner v (grad f y) = fderiv ℝ f y v := by
  have hv := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v
  have h := congrArg (fderiv ℝ f y) hv
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply] at h
  simp only [grad, inner_sum, real_inner_smul_right]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  simp only [smul_eq_mul, axis]
  ring
noncomputable def theta (x : E) (eps : ℝ) (y : E) : ℝ :=
  1 - Shell640.chi ((‖y - x‖ - eps) / eps)
noncomputable def thetaD (x : E) (eps : ℝ) (y : E) : E →L[ℝ] ℝ :=
  (-(Shell640.chiD ((‖y-x‖-eps)/eps) / eps) * ‖y-x‖⁻¹) • innerMap (y-x)
noncomputable def gradGamma (w : E) : E := (4 * Real.pi * ‖w‖^3)⁻¹ • w
noncomputable def greenField (f : E → ℝ) (x y : E) : E :=
  f y • gradGamma (y-x) - gamma (y-x) • grad f y

lemma theta_hasFDerivAt (x y : E) {eps : ℝ} (heps : 0 < eps) :
    HasFDerivAt (theta x eps) (thetaD x eps y) y := by
  by_cases hy : y = x
  · subst y
    have hd : thetaD x eps x = 0 := by
      simp only [thetaD, sub_self, norm_zero, inv_zero, mul_zero, zero_smul]
    rw [hd]
    refine (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq ?_
    have hopen : IsOpen {z : E | ‖z-x‖ < eps} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [hopen.mem_nhds (by simpa using heps)] with z hz
    simp only [theta]
    have ht : (‖z-x‖-eps)/eps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le
    simp [Shell640.chi, ht]
  · have hnorm := (Shell640.hasFDerivAt_norm' (sub_ne_zero.2 hy)).comp y
      ((hasFDerivAt_id y).sub_const x)
    have hin : HasFDerivAt (fun z : E => (‖z-x‖-eps)/eps)
        (eps⁻¹ • ‖y-x‖⁻¹ • innerSL ℝ (y-x)) y := by
      convert (hnorm.sub_const eps).const_smul eps⁻¹ using 1
      · funext z
        simp only [Function.comp_apply, id_eq, smul_eq_mul, div_eq_inv_mul]
    have hc := (Shell640.chi_hasDerivAt ((‖y-x‖-eps)/eps)).comp_hasFDerivAt y hin
    have hh := hc.const_sub 1
    convert hh using 1
    ext v
    simp only [thetaD, innerMap, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply, smul_eq_mul]
    ring
    rfl
lemma theta_fderiv_apply (x y v : E) {eps : ℝ} (heps : 0 < eps) :
    fderiv ℝ (theta x eps) y v =
      -(Shell640.chiD ((‖y-x‖-eps)/eps) / eps) * ‖y-x‖⁻¹ * inner (y-x) v := by
  rw [(theta_hasFDerivAt x y heps).fderiv]
  simp only [thetaD, innerMap, ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]
  rfl
lemma theta_vanish_off_shell (f : E → ℝ) (x y : E) {eps : ℝ} (heps : 0 < eps)
    (hy : y ∉ (fun y : E => ‖y-x‖) ⁻¹' Ioo eps (2*eps)) :
    fderiv ℝ (theta x eps) y (greenField f x y) = 0 := by
  rw [theta_fderiv_apply x y _ heps]
  simp only [mem_preimage, mem_Ioo, not_and_or, not_lt] at hy
  rcases hy with hy | hy
  · rw [Shell640.chiD_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le)]
    ring
  · rw [Shell640.chiD_of_one_le ((one_le_div heps).2 (by linarith))]
    ring
lemma shell_radial_value (f : E → ℝ) (x : E) {eps r : ℝ} (heps : 0 < eps) (hr : 0 < r)
    (w : sphere (0:E) 1) :
    r^2 * fderiv ℝ (theta x eps) (x+r • (w:E)) (greenField f x (x+r • (w:E))) =
      -Shell640.chiD ((r-eps)/eps) / (eps*(4*Real.pi)) *
        (f (x+r • (w:E)) + r * fderiv ℝ f (x+r • (w:E)) (w:E)) := by
  have hn : ‖r • (w:E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere w, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  rw [theta_fderiv_apply x _ _ heps]
  simp only [greenField, gradGamma, gamma, add_sub_cancel_left, hn, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, inner_grad, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere w, one_pow]
  field_simp
  <;> ring

lemma shell_integrand_continuousOn (f : E → ℝ) (x : E) {eps : ℝ} (heps : 0 < eps)
    (U : Set E) (hf : ContinuousOn f U) (hdf : ContinuousOn (fderiv ℝ f) U)
    (hKU : (fun y : E => ‖y-x‖) ⁻¹' Icc eps (2*eps) ⊆ U) :
    ContinuousOn (fun y => fderiv ℝ (theta x eps) y (greenField f x y))
      ((fun y : E => ‖y-x‖) ⁻¹' Icc eps (2*eps)) := by
  set K := (fun y : E => ‖y-x‖) ⁻¹' Icc eps (2*eps)
  have hn : ContinuousOn (fun y : E => ‖y-x‖) K :=
    (continuous_id.sub continuous_const).norm.continuousOn
  have hn0 : ∀ y ∈ K, ‖y-x‖ ≠ 0 := by
    intro y hy
    exact (lt_of_lt_of_le heps hy.1).ne'
  have hc := (continuousOn_const.mul (hn.pow 3)).inv₀ (fun y hy => by
    exact mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero) (pow_ne_zero 3 (hn0 y hy)))
  have ht : ContinuousOn (fun y : E => -(Shell640.chiD ((‖y-x‖-eps)/eps) / eps)) K :=
    (((Shell640.continuous_chiD.comp (((continuous_id.sub continuous_const).norm.sub
      continuous_const).div_const eps)).div_const eps).neg).continuousOn
  have hd : ContinuousOn (fun y : E => fderiv ℝ f y (y-x)) K :=
    (hdf.mono hKU).clm_apply (continuous_id.sub continuous_const).continuousOn
  simp only [theta_fderiv_apply x _ _ heps, greenField, gradGamma, gamma,
    inner_sub_right, real_inner_smul_right, inner_grad, real_inner_self_eq_norm_sq]
  simp only [← inner_sub_right, real_inner_self_eq_norm_sq]
  exact (ht.mul (hn.inv₀ hn0)).mul (((hf.mono hKU).mul (hc.mul (hn.pow 2))).sub
    ((continuousOn_const.div (continuousOn_const.mul hn) (fun y hy =>
      mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero) (hn0 y hy))).mul hd))

noncomputable def rescaled (f : E → ℝ) (x : E) (eps : ℝ)
    (w : sphere (0:E) 1) (t : ℝ) : ℝ :=
  -Shell640.chiD t / (4*Real.pi) *
    (f (x+(eps+eps*t) • (w:E)) +
      (eps+eps*t) * fderiv ℝ f (x+(eps+eps*t) • (w:E)) (w:E))

lemma shell_integral_rescaled (f : E → ℝ) (x : E) {eps : ℝ} (heps : 0 < eps)
    (U : Set E) (hf : ContinuousOn f U) (hdf : ContinuousOn (fderiv ℝ f) U)
    (hKU : (fun y : E => ‖y-x‖) ⁻¹' Icc eps (2*eps) ⊆ U) :
    (∫ y, fderiv ℝ (theta x eps) y (greenField f x y)) =
      ∫ w : sphere (0:E) 1, (∫ t in (0:ℝ)..1, rescaled f x eps w t)
        ∂((volume : Measure E).toSphere) := by
  set g : E → ℝ := fun y => fderiv ℝ (theta x eps) y (greenField f x y)
  have hK : IsCompact ((fun y : E => ‖y-x‖) ⁻¹' Icc eps (2*eps)) :=
    (isCompact_closedBall x (2*eps)).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_id.sub continuous_const).norm)
      (fun y hy => by simpa [mem_closedBall, dist_eq_norm] using hy.2)
  have hg : IntegrableOn g ((fun y : E => ‖y-x‖) ⁻¹' Ioo eps (2*eps)) :=
    ((shell_integrand_continuousOn f x heps U hf hdf hKU).integrableOn_compact hK).mono_set
      (preimage_mono Ioo_subset_Icc_self)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => theta_vanish_off_shell f x y heps hy),
    Polar634.polar_integral_radialSet_translate _ _ measurableSet_Ioo x hg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hs : Ioi (0:ℝ) ∩ Ioo eps (2*eps) = Ioo eps (2*eps) :=
    inter_eq_right.2 (fun r hr => heps.trans hr.1)
  rw [hs]
  dsimp only
  have he : (∫ r in Ioo eps (2*eps), r^2 * g (x+r • (w:E))) =
      ∫ r in Ioo eps (2*eps), -Shell640.chiD ((r-eps)/eps) / (eps*(4*Real.pi)) *
        (f (x+r • (w:E)) + r * fderiv ℝ f (x+r • (w:E)) (w:E)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact shell_radial_value f x heps (heps.trans hr.1) w
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  set h : ℝ → ℝ := fun r => -Shell640.chiD ((r-eps)/eps) / (eps*(4*Real.pi)) *
    (f (x+r • (w:E)) + r * fderiv ℝ f (x+r • (w:E)) (w:E))
  have hsub : (∫ r in eps..2*eps, h r) = eps • ∫ t in (0:ℝ)..1, h (eps+eps*t) := by
    rw [intervalIntegral.integral_comp_add_mul h heps.ne' eps, smul_smul,
      mul_inv_cancel₀ heps.ne', one_smul, mul_zero, add_zero, mul_one]
    congr 1
    ring
  rw [hsub, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have heq : (eps+eps*t-eps)/eps = t := by field_simp
  simp only [h, rescaled, heq]
  field_simp
  <;> ring


lemma gamma_gradient_off_zero {w : E} (hw : w ≠ 0) : grad gamma w = gradGamma w := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_grad, gamma_fderiv_apply hw]
  simp only [gradGamma, real_inner_smul_right]
  rw [real_inner_comm w v]
  ring
noncomputable def literalGreenField (f : E → ℝ) (x y : E) : E :=
  f y • grad gamma (y-x) - gamma (y-x) • grad f y
lemma literal_integrand_eq (f : E → ℝ) (x y : E) {eps : ℝ} (heps : 0 < eps) :
    fderiv ℝ (theta x eps) y (literalGreenField f x y) =
      fderiv ℝ (theta x eps) y (greenField f x y) := by
  by_cases hy : y = x
  · subst y
    simp only [theta_fderiv_apply x x _ heps, sub_self, inner_zero_left, mul_zero]
  · simp only [literalGreenField, greenField, gamma_gradient_off_zero (sub_ne_zero.2 hy)]

end Inner650
