import InnerShell650
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Inner650
noncomputable def clipped (d eps : ℝ) : ℝ := max (-(d/2)) (min eps (d/2))
noncomputable def G (f : E → ℝ) (x : E) (d : ℝ)
    (p : ℝ × sphere (0:E) 1) (t : ℝ) : ℝ :=
  -Shell640.chiD t / (4*Real.pi) *
    (f (x+(clipped d p.1 * (1+Shell640.clamp01 t)) • (p.2:E)) +
      (clipped d p.1 * (1+Shell640.clamp01 t)) *
        fderiv ℝ f (x+(clipped d p.1 * (1+Shell640.clamp01 t)) • (p.2:E)) (p.2:E))
lemma continuous_G (f : E → ℝ) (x : E) (d : ℝ) (hd : 0 < d) (U : Set E)
    (hf : ContinuousOn f U) (hdf : ContinuousOn (fderiv ℝ f) U)
    (hball : ball x (2*d) ⊆ U) : Continuous (Function.uncurry (G f x d)) := by
  have ha : Continuous fun q : (ℝ × sphere (0:E) 1) × ℝ =>
      clipped d q.1.1 * (1+Shell640.clamp01 q.2) :=
    (continuous_const.max (continuous_fst.fst.min continuous_const)).mul
      (continuous_const.add (Shell640.continuous_clamp01.comp continuous_snd))
  have hp : Continuous fun q : (ℝ × sphere (0:E) 1) × ℝ =>
      x+(clipped d q.1.1 * (1+Shell640.clamp01 q.2)) • (q.1.2:E) :=
    continuous_const.add (ha.smul (continuous_subtype_val.comp continuous_fst.snd))
  have hmem : ∀ q : (ℝ × sphere (0:E) 1) × ℝ,
      x+(clipped d q.1.1 * (1+Shell640.clamp01 q.2)) • (q.1.2:E) ∈ U := by
    intro q
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere q.1.2,
      mul_one, Real.norm_eq_abs, abs_mul]
    have hca : |clipped d q.1.1| ≤ d/2 := Shell640.abs_clampd_le hd
    have ht0 : 0 ≤ Shell640.clamp01 q.2 := le_max_left _ _
    have ht1 : Shell640.clamp01 q.2 ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1+Shell640.clamp01 q.2)]
    have hbound := mul_le_mul hca (by linarith : 1+Shell640.clamp01 q.2 ≤ 2)
      (by linarith : 0 ≤ 1+Shell640.clamp01 q.2) (by linarith : 0 ≤ d/2)
    linarith
  have hfc := hf.comp_continuous hp hmem
  have hdc := (hdf.comp_continuous hp hmem).clm_apply
    (continuous_subtype_val.comp continuous_fst.snd)
  unfold Function.uncurry G
  exact (((Shell640.continuous_chiD.comp continuous_snd).neg).div_const (4*Real.pi)).mul
    (hfc.add (ha.mul hdc))

theorem inner_shell_limit_raw (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0:E) 1 ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) (hx : x ∈ ball (0:E) 1) :
    Tendsto (fun eps : ℝ => ∫ y, fderiv ℝ (theta x eps) y (greenField f x y))
      (𝓝[>] 0) (𝓝 (f x * (3 * (volume : Measure E).real (ball 0 1)) / (4*Real.pi))) := by
  have hxin : x ∈ U := hBU (ball_subset_closedBall hx)
  obtain ⟨a, ha, hballa⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxin)
  set d := a/2 with hddef
  have hd : 0 < d := by dsimp [d]; positivity
  have hball : ball x (2*d) ⊆ U := by
    have he : 2*d = a := by dsimp [d]; ring
    rwa [he]
  have hdf := hf.continuousOn_fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  haveI : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set sig := (volume : Measure E).toSphere
  have hF : Continuous fun p : ℝ × sphere (0:E) 1 => ∫ t in (0:ℝ)..1, G f x d p t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_G f x d hd U hf.continuousOn hdf hball) 0 1
  have hPhi : Continuous fun eps : ℝ =>
      ∫ w in univ, (∫ t in (0:ℝ)..1, G f x d (eps,w) t) ∂sig :=
    continuous_parametric_integral_of_continuous
      (f := fun eps w => ∫ t in (0:ℝ)..1, G f x d (eps,w) t)
      (hF.comp continuous_id) isCompact_univ
  have hclip0 : clipped d 0 = 0 := by
    simp only [clipped]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hzero : (∫ w in univ, (∫ t in (0:ℝ)..1, G f x d (0,w) t) ∂sig) =
      f x * (3 * (volume : Measure E).real (ball 0 1)) / (4*Real.pi) := by
    have hi : ∀ w : sphere (0:E) 1, (∫ t in (0:ℝ)..1, G f x d (0,w) t) = f x / (4*Real.pi) := by
      intro w
      have he : (fun t => G f x d (0,w) t) =
          fun t => (-Shell640.chiD t) * ((4*Real.pi)⁻¹ * f x) := by
        funext t
        simp only [G, hclip0, zero_mul, zero_smul, add_zero]
        ring
      rw [he, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
        Shell640.integral_chiD]
      ring
    simp only [hi, Measure.restrict_univ, integral_const, smul_eq_mul]
    dsimp [sig]
    rw [Measure.toSphere_real_apply_univ, Polar634.finrank_E3]
    norm_num
    ring
  have heq : ∀ eps ∈ Ioo (0:ℝ) (d/2),
      (∫ y, fderiv ℝ (theta x eps) y (greenField f x y)) =
        ∫ w in univ, (∫ t in (0:ℝ)..1, G f x d (eps,w) t) ∂sig := by
    intro eps heps
    have hKU : (fun y : E => ‖y-x‖) ⁻¹' Icc eps (2*eps) ⊆ U := by
      intro y hy
      apply hball
      rw [mem_ball, dist_eq_norm]
      have hh : ‖y-x‖ ≤ 2*eps := hy.2
      linarith [heps.2]
    rw [shell_integral_rescaled f x heps.1 U hf.continuousOn hdf hKU, Measure.restrict_univ]
    apply integral_congr_ae
    filter_upwards [] with w
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hcl : clipped d eps = eps := by
      simp only [clipped]
      rw [min_eq_left heps.2.le, max_eq_right (by linarith [heps.1])]
    simp only [rescaled, G, hcl, Shell640.clamp01_of_mem ht.1 ht.2, mul_add, mul_one]
  have hlim := (hPhi.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [hzero] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < d/2 by positivity)] with eps heps
  exact (heq eps heps).symm

theorem inner_shell_limit (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0:E) 1 ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) (hx : x ∈ ball (0:E) 1) :
    Tendsto (fun eps : ℝ => ∫ y, fderiv ℝ (theta x eps) y (literalGreenField f x y))
      (𝓝[>] 0) (𝓝 (f x * (3 * (volume : Measure E).real (ball 0 1)) / (4*Real.pi))) := by
  refine Tendsto.congr' ?_ (inner_shell_limit_raw f U hU hBU hf x hx)
  filter_upwards [self_mem_nhdsWithin] with eps heps
  apply integral_congr_ae
  filter_upwards [] with y
  exact (literal_integrand_eq f x y heps).symm

end Inner650
