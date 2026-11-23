import KWPoissonMollifierKernel

noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap KWCoordinateLaplacian KWRLap453 KWScalarBox
open scoped Topology ContDiff Convolution
namespace KWPoissonMollification

local instance : (volume : Measure Point).IsAddHaarMeasure := volume_haar

private theorem truncate_integrable {S : Set Point} (hS : IsCompact S) {v : Point → ℝ}
    (hv : ContinuousOn v S) : Integrable (S.indicator v) :=
  (integrable_indicator_iff hS.measurableSet).mpr (hv.integrableOn_compact hS)

private theorem commuted (b : ContDiffBump (0 : Point)) (v : Point → ℝ) (x : Point) :
    smooth v (b.normed volume) x = (b.normed volume ⋆[lsmul ℝ ℝ, volume] v) x := by
  change (∫ t, v t * b.normed volume (x-t)) = _
  rw [convolution_eq_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => mul_comm _ _

private theorem test_support (b : ContDiffBump (0 : Point)) (x : Point) :
    tsupport (fun t => b.normed volume (x-t)) ⊆ closedBall x b.rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro t ht
  have h : x-t ∈ Function.support (b.normed (volume : Measure Point)) := ht
  rw [b.support_normed_eq, mem_ball, dist_zero_right] at h
  exact (show dist t x < b.rOut by simpa [dist_eq_norm_sub'] using h).le

theorem weak_convolution {O S : Set Point} (hS : IsCompact S) (hO : S ⊆ O)
    {u g : Point → ℝ} (hu : ContinuousOn u S) (hg : ContinuousOn g S)
    (hw : KWPoisson.WeakOn O u g) (b : ContDiffBump (0 : Point)) {x : Point}
    (hx : closedBall x b.rOut ⊆ S) :
    classicalLap (smooth (S.indicator u) (b.normed volume)) x = smooth (S.indicator g) (b.normed volume) x := by
  let k := b.normed (volume : Measure Point)
  let φ := fun t => k (x-t)
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hφ : ContDiff ℝ 2 φ := (hk.comp (contDiff_const.sub contDiff_id)).of_le two_le_infty
  have hs : tsupport φ ⊆ S := (test_support b x).trans hx
  have hc : HasCompactSupport φ := hS.of_isClosed_subset (isClosed_tsupport φ) hs
  have h := hw φ hφ hc (hs.trans hO)
  have lap (t) : classicalLap φ t = classicalLap k (x-t) := lap_reflected hk x t
  have eq : (fun t => u t * classicalLap φ t - g t * φ t) =
      fun t => S.indicator u t * classicalLap φ t - S.indicator g t * φ t := by
    funext t
    by_cases ht : t ∈ S
    · simp [ht]
    · have hz : t ∉ tsupport φ := fun ht' => ht (hs ht')
      simp [image_eq_zero_of_nmem_tsupport hz,lap_zero_off hz]
  have it {v f : Point → ℝ} (hv : ContinuousOn v S) (hf : Continuous f) :
      Integrable (fun t => S.indicator v t * f t) := by
    simpa only [← Set.indicator_mul_left] using truncate_integrable hS (hv.mul hf.continuousOn)
  rw [eq,integral_sub (it hu (lap_cont hφ)) (it hg hφ.continuous),sub_eq_zero] at h
  rw [lap_smooth (truncate_integrable hS hu).locallyIntegrable hk b.hasCompactSupport_normed]
  simpa only [lap,φ,k,smooth,convolution_def,lsmul_apply,smul_eq_mul] using h

private theorem within {c x t : Point} {R r : ℝ} (hx : x ∈ closedBall c R)
    (hr : r ≤ R) (ht : t ∈ closedBall x r) : t ∈ closedBall c (2*R) := by
  calc
    dist t c ≤ dist t x + dist x c := dist_triangle _ _ _
    _ ≤ 2*R := by linarith [mem_closedBall.mp hx,mem_closedBall.mp ht]

private theorem uniform {c : Point} {R : ℝ} {b : ℕ → ContDiffBump (0 : Point)}
    (hr : ∀ n, (b n).rOut ≤ R) (hl : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    {v : Point → ℝ} (hv : ContinuousOn v (closedBall c (2*R))) :
    TendstoUniformlyOn (fun n => smooth ((closedBall c (2*R)).indicator v) ((b n).normed volume))
      v atTop (closedBall c R) := by
  let S := closedBall c (2*R)
  have hS : IsCompact S := isCompact_closedBall _ _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hv'⟩ := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hv) (ε/2) (half_pos hε)
  filter_upwards [hl.eventually_lt_const hδ] with n hn x hx
  have hx' : x ∈ S := within hx (hr n) (mem_closedBall_self (b n).rOut_pos.le)
  have hcon := (b n).dist_normed_convolution_le (μ := volume) (x₀ := x)
    (truncate_integrable hS hv).aestronglyMeasurable (ε := ε/2) (by
      intro t ht
      have ht' : t ∈ S := within hx (hr n) (ball_subset_closedBall ht)
      rw [indicator_of_mem ht',indicator_of_mem hx']
      exact (hv' t ht' x hx' ((mem_ball.mp ht).trans hn)).le)
  rw [indicator_of_mem hx', ← commuted] at hcon
  rw [dist_comm (v x)]
  exact hcon.trans_lt (half_lt_self hε)

theorem local_approximation {O : Set Point} (hO : IsOpen O) {u g : Point → ℝ}
    (hu : ContinuousOn u O) (hg : ContinuousOn g O) (hw : KWPoisson.WeakOn O u g)
    {c : Point} (hc : c ∈ O) :
    ∃ R : ℝ, 0 < R ∧ closedBall c R ⊆ O ∧ ∃ F : ℕ → Point → ℝ,
      (∀ n, ContDiff ℝ ∞ (F n)) ∧ TendstoUniformlyOn F u atTop (closedBall c R) ∧
      TendstoUniformlyOn (fun n => classicalLap (F n)) g atTop (closedBall c R) := by
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hc)
  let R := a/3
  have hR : 0<R := by dsimp [R]; positivity
  have hS : closedBall c (2*R) ⊆ O :=
    (closedBall_subset_ball (by dsimp [R]; linarith : 2*R<a)).trans hball
  let r := fun n : ℕ => R/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let b := fun n : ℕ => (⟨r n/2,r n,half_pos (hp n),half_lt_self (hp n)⟩ : ContDiffBump (0:Point))
  have hr (n : ℕ) : (b n).rOut ≤ R := by
    change R/((n:ℝ)+1) ≤ R
    exact div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hl : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    simpa [b,r,div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
  let S := closedBall c (2*R)
  let F := fun n => smooth (S.indicator u) ((b n).normed volume)
  refine ⟨R,hR,(closedBall_subset_closedBall (by linarith : R ≤ 2*R)).trans hS,F,?_,uniform hr hl (hu.mono hS),?_⟩
  · intro n
    exact smooth_contDiff (truncate_integrable (isCompact_closedBall _ _) (hu.mono hS)).locallyIntegrable
      (b n).contDiff_normed (b n).hasCompactSupport_normed
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform hr hl (hg.mono hS)) ε hε] with n hn x hx
    rw [show classicalLap (F n) x = _ from weak_convolution (isCompact_closedBall _ _) hS
      (hu.mono hS) (hg.mono hS) hw (b n) (fun _ ht => within hx (hr n) ht)]
    exact hn x hx

end KWPoissonMollification
