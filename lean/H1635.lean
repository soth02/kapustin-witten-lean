import Assemble635

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Convolution
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

/-- S4b (1): derivative of the untruncated kernel away from 0. -/
theorem kernel_hasFDerivAt {y : Space} (hy : y ≠ 0) :
    HasFDerivAt (fun z : Space => (4 * Real.pi * ‖z‖)⁻¹) (K' y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hd : DifferentiableAt ℝ (fun z : Space => ‖z‖) y :=
    (contDiffAt_norm ℝ hy (n := 1)).differentiableAt le_rfl
  set D := fderiv ℝ (fun z : Space => ‖z‖) y with hD
  have h1 : HasFDerivAt (fun z : Space => ‖z‖ * ‖z‖) (‖y‖ • D + ‖y‖ • D) y :=
    hd.hasFDerivAt.mul hd.hasFDerivAt
  have h2 : HasFDerivAt (fun z : Space => ‖z‖ * ‖z‖) ((2:ℕ) • innerSL ℝ y) y := by
    have := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    simpa [pow_two] using this
  have hu : ‖y‖ • D + ‖y‖ • D = (2:ℕ) • innerSL ℝ y := h1.unique h2
  have hDv : ∀ v, D v = ‖y‖⁻¹ * inner y v := by
    intro v
    have := congrArg (fun L : Space →L[ℝ] ℝ => L v) hu
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      innerSL_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
    have e : D v * ‖y‖ = inner y v := by linarith
    rw [← e, mul_comm, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  have hc : HasFDerivAt (fun z : Space => 4 * Real.pi * ‖z‖) ((4 * Real.pi) • D) y :=
    hd.hasFDerivAt.const_mul _
  have hne : 4 * Real.pi * ‖y‖ ≠ 0 := by positivity
  have hi := (hasFDerivAt_inv hne).comp y hc
  convert hi using 1
  ext v
  simp only [K', ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, hDv]
  field_simp
  ring

/-- S4b (2): on the annulus `2ε < ‖y‖ < 3` the truncated kernel has the kernel derivative. -/
theorem fderiv_phi_annulus {ε : ℝ} (hε : 0 < ε) {y : Space} (h2 : 2 * ε < ‖y‖) (h3 : ‖y‖ < 3) :
    fderiv ℝ (phi ε) y = K' y := by
  have hy : y ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith
  have hopen : IsOpen {z : Space | 2 * ε < ‖z‖ ∧ ‖z‖ < 3} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hev : phi ε =ᶠ[𝓝 y] fun z : Space => (4 * Real.pi * ‖z‖)⁻¹ := by
    filter_upwards [hopen.mem_nhds ⟨h2, h3⟩] with z hz
    rw [phi, eta_eq_one hε hz.1.le hz.2.le, one_div]
  rw [hev.fderiv_eq]
  exact (kernel_hasFDerivAt hy).fderiv

/-- S4b (3): inside radius `ε` the truncated kernel has zero derivative. -/
theorem fderiv_phi_inner {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 3) {y : Space} (hy : ‖y‖ < ε) :
    fderiv ℝ (phi ε) y = 0 := by
  have hev : phi ε =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball (0:Space) ε by simpa using hy)] with z hz
    exact phi_eq_zero_of_lt hε hε3 (by simpa using hz)
  rw [hev.fderiv_eq]
  exact fderiv_const_apply 0

/-- S4c: the uniform transition-region bound. -/
def TransitionBoundProp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Space, ‖y‖ ≤ 2 * ε →
    ‖fderiv ℝ (phi ε) y‖ ≤ C * (‖y‖ ^ 2)⁻¹

/-- S4c (1): a sup bound for the derivative of the smooth transition on `[0,1]`. -/
theorem smoothTransition_deriv_bound : ∃ C0 : ℝ, ∀ s ∈ Icc (0:ℝ) 1,
    ‖deriv Real.smoothTransition s‖ ≤ C0 := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact (isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn

end KWNewtonCutoff635
