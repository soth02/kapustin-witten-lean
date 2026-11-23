import Step618
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Convolution
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

/-! The 610 R3 step family for clause (a), each step a separate declaration.

S1 cutoff `eta`, S1' truncated kernel `phi` (smooth, compactly supported),
S2 truncated potentials `F`, derivatives `F'` (binder `h2` of
`hasFDerivAt_of_tendstoUniformlyOnFilter`), S3 pointwise convergence (binder `h3`),
S4 uniform convergence of `F'` (binder `h1`). -/

/-- S1: cutoff. Inner radius `ε` (vanishes on `‖y‖ ≤ ε`, equals 1 from `2ε` to `3`),
outer cut from `3` to `4`. -/
noncomputable def eta (ε : ℝ) (y : Space) : ℝ :=
  Real.smoothTransition (‖y‖ / ε - 1) - Real.smoothTransition (‖y‖ - 3)

/-- S1': truncated kernel. -/
noncomputable def phi (ε : ℝ) (y : Space) : ℝ := eta ε y / (4 * Real.pi * ‖y‖)

/-- The ball density (459 `newton` integrand numerator). -/
noncomputable def dens (f : Space → ℝ) : Space → ℝ := (ball (0:Space) 1).indicator (lap f)

theorem eta_eq_zero_of_lt {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 3) {y : Space} (hy : ‖y‖ < ε) :
    eta ε y = 0 := by
  unfold eta
  rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos]
  · simp
  · linarith
  · rw [sub_nonpos, div_le_one hε]; exact hy.le

theorem eta_eq_one {ε : ℝ} (hε : 0 < ε) {y : Space} (h2 : 2 * ε ≤ ‖y‖) (h3 : ‖y‖ ≤ 3) :
    eta ε y = 1 := by
  unfold eta
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
  · simp
  · linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith

theorem eta_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) {y : Space} (h4 : 4 ≤ ‖y‖) :
    eta ε y = 0 := by
  unfold eta
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le]
  · simp
  · linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith

/-- S1' (a): the truncated kernel vanishes near the singularity. -/
theorem phi_eq_zero_of_lt {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 3) {y : Space} (hy : ‖y‖ < ε) :
    phi ε y = 0 := by
  simp [phi, eta_eq_zero_of_lt hε hε3 hy]

/-- S1' (b): compact support. -/
theorem phi_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    HasCompactSupport (phi ε) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:Space) 4) fun y hy => ?_
  have h4 : 4 ≤ ‖y‖ := by
    simp only [mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
  simp [phi, eta_eq_zero_of_ge hε hε2 h4]

/-- S1' (c): the truncated kernel is `C¹`. -/
theorem phi_contDiff {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 3) : ContDiff ℝ 1 (phi ε) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < ε
  · have hmem : ball (0:Space) ε ∈ 𝓝 y := isOpen_ball.mem_nhds (by simpa using hy)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with z hz
    exact phi_eq_zero_of_lt hε hε3 (by simpa using hz)
  · have hy0 : y ≠ 0 := by
      intro h; apply hy; rw [h, norm_zero]; exact hε
    have hn : ContDiffAt ℝ 1 (fun z : Space => ‖z‖) y := contDiffAt_norm ℝ hy0
    unfold phi eta
    refine ContDiffAt.div ?_ (contDiffAt_const.mul hn) ?_
    · exact (Real.smoothTransition.contDiffAt.comp y ((hn.div_const ε).sub contDiffAt_const)).sub
        (Real.smoothTransition.contDiffAt.comp y (hn.sub contDiffAt_const))
    · have : 0 < ‖y‖ := norm_pos_iff.2 hy0
      positivity

theorem dens_integrable {f : Space → ℝ} {M0 M2 : ℝ} (hd : BallData f 0 1 M0 M2) :
    Integrable (dens f) := by
  obtain ⟨U, hU, hBU, hf, _⟩ := hd
  have hc : ContinuousOn (lap f) (closedBall (0:Space) 1) := (lap_continuousOn hU hf).mono hBU
  exact ((hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall).integrable_indicator measurableSet_ball

/-- S2: truncated potentials. -/
noncomputable def F (f : Space → ℝ) (ε : ℝ) (x : Space) : ℝ :=
  -((dens f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] phi ε) x)

/-- S2: their candidate derivatives. -/
noncomputable def F' (f : Space → ℝ) (ε : ℝ) (x : Space) : Space →L[ℝ] ℝ :=
  -((dens f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR Space, volume] fderiv ℝ (phi ε)) x)

/-- S2 = binder `h2` pointwise: each truncated potential is differentiable, derivative `F'`. -/
theorem F_hasFDerivAt {f : Space → ℝ} {M0 M2 : ℝ} (hd : BallData f 0 1 M0 M2) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 2) (x : Space) : HasFDerivAt (F f ε) (F' f ε x) x :=
  (HasCompactSupport.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (phi_hasCompactSupport hε hε2) (dens_integrable hd).locallyIntegrable (phi_contDiff hε (by linarith)) x).neg

/-- Binder `h2` of `hasFDerivAt_of_tendstoUniformlyOnFilter` in its filter form. -/
theorem binder_h2 {f : Space → ℝ} {M0 M2 : ℝ} (hd : BallData f 0 1 M0 M2) :
    ∀ᶠ n : ℝ × Space in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 0, HasFDerivAt (F f n.1) (F' f n.1 n.2) n.2 := by
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [h.prod_inl (𝓝 (0:Space))] with n hn
  exact F_hasFDerivAt hd hn.1 hn.2 n.2

end KWNewtonCutoff635
