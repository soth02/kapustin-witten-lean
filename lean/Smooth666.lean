import Layer666
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Harm666
open Inner650

theorem gamma_smooth : ContDiffOn ℝ ⊤ gamma {w : E | w ≠ 0} := by
  intro w hw
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h : ContDiffAt ℝ ⊤ (fun w : E => -1 / (4 * Real.pi * ‖w‖)) w :=
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_norm ℝ hw))
      (mul_ne_zero (by positivity) hn)
  exact h.contDiffWithinAt

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma smooth_fderiv (k : E → F) (hk : ContDiffOn ℝ ⊤ k {w : E | w ≠ 0}) :
    ContDiffOn ℝ ⊤ (fderiv ℝ k) {w : E | w ≠ 0} :=
  hk.fderiv_of_isOpen isOpen_ne (by simp)

lemma layer_hasFDerivAt' (g : S → ℝ) (hg : Continuous g) (k : E → F)
    (hk : ContDiffOn ℝ ⊤ k {w : E | w ≠ 0}) (x : E) (hx : x ∈ ball (0 : E) 1) :
    HasFDerivAt (L g k) (-(L g (fderiv ℝ k) x)) x :=
  layer_hasFDerivAt g hg k (hk.of_le le_top) x hx

lemma layer_fderiv_ev (g : S → ℝ) (hg : Continuous g) (k : E → F)
    (hk : ContDiffOn ℝ ⊤ k {w : E | w ≠ 0}) (x : E) (hx : x ∈ ball (0 : E) 1) :
    fderiv ℝ (L g k) =ᶠ[𝓝 x] fun y => -(L g (fderiv ℝ k) y) :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
    (fun y hy => (layer_hasFDerivAt' g hg k hk y hy).fderiv)

theorem layer_contDiffOn2 (g : S → ℝ) (hg : Continuous g) (k : E → F)
    (hk : ContDiffOn ℝ ⊤ k {w : E | w ≠ 0}) : ContDiffOn ℝ 2 (L g k) (ball (0 : E) 1) := by
  have hk1 := smooth_fderiv k hk
  have hk2 := smooth_fderiv _ hk1
  have d : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (m : E → G),
      ContDiffOn ℝ ⊤ m {w : E | w ≠ 0} → DifferentiableOn ℝ (L g m) (ball (0 : E) 1) :=
    fun m hm y hy => (layer_hasFDerivAt' g hg m hm y hy).differentiableAt.differentiableWithinAt
  have e : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (m : E → G),
      ContDiffOn ℝ ⊤ m {w : E | w ≠ 0} →
        EqOn (fderiv ℝ (L g m)) (fun y => -(L g (fderiv ℝ m) y)) (ball (0 : E) 1) :=
    fun m hm y hy => (layer_hasFDerivAt' g hg m hm y hy).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
  refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2 ⟨d k hk, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (e k hk)
  refine ContDiffOn.neg ?_
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num]
  refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2 ⟨d _ hk1, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (e _ hk1)
  exact contDiffOn_zero.2 (d _ hk2).continuousOn.neg

theorem layer_fderiv2 (g : S → ℝ) (hg : Continuous g) (k : E → F)
    (hk : ContDiffOn ℝ ⊤ k {w : E | w ≠ 0}) (x : E) (hx : x ∈ ball (0 : E) 1) :
    HasFDerivAt (fun y => -(L g (fderiv ℝ k) y)) (L g (fderiv ℝ (fderiv ℝ k)) x) x := by
  have := (layer_hasFDerivAt' g hg _ (smooth_fderiv k hk) x hx).neg
  simpa using this

lemma layer_integrand_cont (g : S → ℝ) (hg : Continuous g) (k : E → F)
    (hk : ContDiffOn ℝ ⊤ k {w : E | w ≠ 0}) (x : E) (hx : x ∈ ball (0 : E) 1) :
    Continuous (fun z : S => g z • k ((z : E) - x)) :=
  hg.smul (hk.continuousOn.comp_continuous (continuous_subtype_val.sub continuous_const)
    (fun z => sub_ne_zero_of_ball hx z))

theorem layer_trace (g : S → ℝ) (hg : Continuous g) (k : E → ℝ)
    (hk : ContDiffOn ℝ ⊤ k {w : E | w ≠ 0}) (x : E) (hx : x ∈ ball (0 : E) 1) :
    ∑ i : Fin 3, L g (fderiv ℝ (fderiv ℝ k)) x (KWP7Ball459.axis i) (KWP7Ball459.axis i) =
      ∫ z : S, g z * KWP7Ball459.lap k ((z : E) - x) ∂σ := by
  have hk2 := smooth_fderiv _ (smooth_fderiv k hk)
  have hc := layer_integrand_cont g hg _ hk2 x hx
  have hI : ∀ i : Fin 3, L g (fderiv ℝ (fderiv ℝ k)) x (KWP7Ball459.axis i) (KWP7Ball459.axis i) =
      ∫ z : S, g z * fderiv ℝ (fderiv ℝ k) ((z : E) - x) (KWP7Ball459.axis i) (KWP7Ball459.axis i) ∂σ := by
    intro i
    unfold L
    rw [ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ContinuousLinearMap.integral_apply]
    · simp
    · exact ((hc.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [hI]
  rw [← integral_finset_sum]
  · congr 1; ext z; simp [KWP7Ball459.lap, Finset.mul_sum]
  · intro i _
    have := (hc.clm_apply (continuous_const (y := KWP7Ball459.axis i))).clm_apply (continuous_const (y := KWP7Ball459.axis i))
    refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _))
    have h2 : Continuous fun z : S => g z • fderiv ℝ (fderiv ℝ k) ((z : E) - x) (KWP7Ball459.axis i) (KWP7Ball459.axis i) := by
      simpa using this
    simpa using h2
end Harm666
