import LeafStatements1157

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace KerRealBallRadialDerivative1159
open BallMeanBinding1157

theorem radial_image_closed (a : E) (R s : ℝ) (hs : |s| ≤ R)
    (v : E) (hv : v ∈ Metric.closedBall (0 : E) 1) :
    a + s • v ∈ Metric.closedBall a R := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc
    |s| * ‖v‖ ≤ |s| * 1 := mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hv) (abs_nonneg s)
    _ ≤ R := by simpa using hs

theorem pullback_value_integrable (g : E → ℝ) (U : Set E)
    (hg : ContinuousOn g U) (a : E) (R s : ℝ)
    (hRU : Metric.closedBall a R ⊆ U) (hs : |s| ≤ R) :
    Integrable (fun v : E => g (a + s • v))
      (volume.restrict (Metric.ball (0 : E) 1)) := by
  have hc : ContinuousOn (fun v : E => g (a + s • v))
      (Metric.closedBall (0 : E) 1) :=
    hg.comp (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
      (fun v hv => hRU (radial_image_closed a R s hs v hv))
  exact (hc.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set
    Metric.ball_subset_closedBall

theorem pullback_directional_integrable (g : E → ℝ) (U : Set E)
    (hDc : ContinuousOn (fderiv ℝ g) U) (a : E) (R s : ℝ)
    (hRU : Metric.closedBall a R ⊆ U) (hs : |s| ≤ R) :
    Integrable (fun v : E => fderiv ℝ g (a + s • v) v)
      (volume.restrict (Metric.ball (0 : E) 1)) := by
  have hc : ContinuousOn (fun v : E => fderiv ℝ g (a + s • v))
      (Metric.closedBall (0 : E) 1) :=
    hDc.comp (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
      (fun v hv => hRU (radial_image_closed a R s hs v hv))
  exact ((hc.clm_apply continuous_id.continuousOn).integrableOn_compact
    (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall

theorem radial_line_derivative (g : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) g U)
    (a : E) (R s : ℝ) (hRU : Metric.closedBall a R ⊆ U) (hs : |s| ≤ R)
    (v : E) (hv : v ∈ Metric.closedBall (0 : E) 1) :
    HasDerivAt (fun s : ℝ => g (a + s • v)) (fderiv ℝ g (a + s • v) v) s := by
  have hx : a + s • v ∈ U := hRU (radial_image_closed a R s hs v hv)
  have hd := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => a + s • v) v s := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const s a).add ((hasDerivAt_id s).smul_const v)
  exact hd.hasFDerivAt.comp_hasDerivAt s hl

theorem uniform_radial_bound (g : E → ℝ) (U : Set E)
    (hDc : ContinuousOn (fderiv ℝ g) U) (a : E) (R : ℝ)
    (hRU : Metric.closedBall a R ⊆ U) :
    ∃ C : ℝ, ∀ s : ℝ, |s| ≤ R → ∀ v ∈ Metric.closedBall (0 : E) 1,
      ‖fderiv ℝ g (a + s • v) v‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn
    (hDc.mono hRU)
  refine ⟨max M 0, ?_⟩
  intro s hs v hv
  have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  calc
    ‖fderiv ℝ g (a + s • v) v‖ ≤ ‖fderiv ℝ g (a + s • v)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ max M 0 * 1 := mul_le_mul
      ((hM _ (radial_image_closed a R s hs v hv)).trans (le_max_left _ _))
      hv1 (norm_nonneg _) (le_max_right _ _)
    _ = max M 0 := mul_one _

set_option maxHeartbeats 400000 in
theorem ball_radial_derivative1159 :
  ∀ (g : E → ℝ) (U : Set E),
  IsOpen U → ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) g U →
  ∀ (a : E) (R : ℝ), 0 < R → Metric.closedBall a R ⊆ U →
  ∀ t ∈ Ioo (-R) R, HasDerivAt (avgNumerator g a) (radialIntegral g a t) t := by
  intro g U hU hg a R hR hRU t ht
  have htR : |t| < R := abs_lt.mpr ht
  have hDc : ContinuousOn (fderiv ℝ g) U :=
    hg.continuousOn_fderiv_of_isOpen hU (by norm_num)
  obtain ⟨C, hC⟩ := uniform_radial_bound g U hDc a R hRU
  have hvalue := pullback_value_integrable g U hg.continuousOn a R
  have hderiv := pullback_directional_integrable g U hDc a R
  let ε : ℝ := (R - |t|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlocal : ∀ s ∈ Metric.ball t ε, |s| ≤ R := by
    intro s hs
    have hd : |s - t| < ε := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
    have ha : |s| ≤ |s - t| + |t| := by
      simpa only [sub_add_cancel] using (abs_add (s - t) t)
    dsimp [ε] at hd
    linarith
  have hbound : ∀ᵐ v ∂(volume.restrict (Metric.ball (0 : E) 1)),
      ∀ s ∈ Metric.ball t ε, ‖fderiv ℝ g (a + s • v) v‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    intro s hs
    exact hC s (hlocal s hs) v (Metric.ball_subset_closedBall hv)
  have hdiff : ∀ᵐ v ∂(volume.restrict (Metric.ball (0 : E) 1)),
      ∀ s ∈ Metric.ball t ε,
        HasDerivAt (fun s : ℝ => g (a + s • v)) (fderiv ℝ g (a + s • v) v) s := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    intro s hs
    exact radial_line_derivative g U hU hg a R s hRU (hlocal s hs) v
      (Metric.ball_subset_closedBall hv)
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun v : E => g (a + s • v)) (volume.restrict (Metric.ball (0 : E) 1)) := by
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    exact (hvalue s hRU (hlocal s hs)).aestronglyMeasurable
  have hbint : Integrable (fun _ : E => C)
      (volume.restrict (Metric.ball (0 : E) 1)) :=
    ((continuousOn_const : ContinuousOn (fun _ : E => C)
      (Metric.closedBall (0 : E) 1)).integrableOn_compact
        (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Metric.ball (0 : E) 1))
    (F := fun s v => g (a + s • v))
    (F' := fun s v => fderiv ℝ g (a + s • v) v) (bound := fun _ => C) hε hmeas
    (hvalue t hRU htR.le) (hderiv t hRU htR.le).aestronglyMeasurable hbound hbint hdiff).2

end KerRealBallRadialDerivative1159
