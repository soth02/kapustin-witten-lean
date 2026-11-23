import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convolution

/-!
# Planar weak-dbar Weyl lemma (1177), leaves.
dbar of a real-differentiable `φ : ℂ → ℂ` is spelled as in KerRealCenteredPompeiu845:
`(fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2`.
-/

namespace KerRealPlanarDbarWeyl1177

open MeasureTheory Metric

/-- (A) A real-differentiable map with vanishing dbar at `x` is complex-differentiable at `x`. -/
theorem differentiableAt_of_dbar_eq_zero {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℝ f x)
    (h : (fderiv ℝ f x 1 + Complex.I * fderiv ℝ f x Complex.I) / 2 = 0) :
    DifferentiableAt ℂ f x := by
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  set D := fderiv ℝ f x with hD
  have h2 : D 1 + Complex.I * D Complex.I = 0 := by
    rcases div_eq_zero_iff.mp h with h' | h'
    · exact h'
    · norm_num at h'
  have hI : D Complex.I = Complex.I * D 1 := by
    linear_combination (-Complex.I) * h2 + (D Complex.I) * Complex.I_sq
  have hv : ∀ v : ℂ, D v = v * D 1 := by
    intro v
    have hvd : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hvd]
    rw [map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im v]
    ring
  refine ⟨ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (D 1), ?_⟩
  ext v
  simp [hv v]

/-- The complexified normed bump. -/
noncomputable def psi (b : ContDiffBump (0 : ℂ)) : ℂ → ℂ :=
  fun t => ((b.normed volume t : ℝ) : ℂ)

theorem psi_contDiff (b : ContDiffBump (0 : ℂ)) : ContDiff ℝ (↑(⊤ : ℕ∞)) (psi b) :=
  Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (μ := volume))

theorem psi_hasCompactSupport (b : ContDiffBump (0 : ℂ)) : HasCompactSupport (psi b) :=
  (b.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero

theorem psi_eq_zero (b : ContDiffBump (0 : ℂ)) {y : ℂ} (hy : b.rOut ≤ ‖y‖) : psi b y = 0 := by
  have : y ∉ Function.support (b.normed volume) := by
    rw [b.support_normed_eq]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  simp [psi, Function.nmem_support.mp this]

/-- The mollification `H ⋆ ψ_b` with `H` on the left. -/
noncomputable def moll (b : ContDiffBump (0 : ℂ)) (H : ℂ → ℂ) : ℂ → ℂ :=
  convolution H (psi b) (ContinuousLinearMap.mul ℝ ℂ) volume

theorem moll_hasFDerivAt (b : ContDiffBump (0 : ℂ)) {H : ℂ → ℂ} (hH : Continuous H) (x : ℂ) :
    HasFDerivAt (moll b H)
      (convolution H (fderiv ℝ (psi b)) ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) volume x) x :=
  (psi_hasCompactSupport b).hasFDerivAt_convolution_right _ hH.locallyIntegrable
    ((psi_contDiff b).of_le (by exact_mod_cast le_top)) x

/-- Applying the derivative of the mollification to a direction `v`. -/
theorem moll_fderiv_apply (b : ContDiffBump (0 : ℂ)) {H : ℂ → ℂ} (hH : Continuous H) (x v : ℂ) :
    fderiv ℝ (moll b H) x v = ∫ t, H t * fderiv ℝ (psi b) (x - t) v := by
  rw [(moll_hasFDerivAt b hH x).fderiv, convolution_def]
  have hint : Integrable (fun t => ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ (H t))
      (fderiv ℝ (psi b) (x - t))) volume :=
    ((psi_hasCompactSupport b).fderiv (𝕜 := ℝ)).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) hH.locallyIntegrable
      ((psi_contDiff b).continuous_fderiv (by exact_mod_cast le_top)) x
  rw [ContinuousLinearMap.integral_apply hint]
  simp [ContinuousLinearMap.precompR_apply]

/-- The derivative of the translated reflected bump `t ↦ ψ (x - t)`. -/
theorem fderiv_psi_reflect (b : ContDiffBump (0 : ℂ)) (x t v : ℂ) :
    fderiv ℝ (fun s => psi b (x - s)) t v = -(fderiv ℝ (psi b) (x - t) v) := by
  have hd : DifferentiableAt ℝ (psi b) (x - t) :=
    ((psi_contDiff b).differentiable (by exact_mod_cast le_top)) _
  have h1 : HasFDerivAt (fun s : ℂ => x - s) (-(ContinuousLinearMap.id ℝ ℂ)) t :=
    (hasFDerivAt_id t).const_sub x
  have h2 := hd.hasFDerivAt.comp t h1
  rw [show (fun s => psi b (x - s)) = (psi b) ∘ (fun s : ℂ => x - s) from rfl, h2.fderiv]
  simp

/-- Step (c): the dbar of the mollification at `x` vanishes when the bump around `x` sits in the ball. -/
theorem moll_dbar_eq_zero (b : ContDiffBump (0 : ℂ)) {H : ℂ → ℂ} {q0 : ℂ} {ρ : ℝ}
    (hH : Continuous H)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball q0 ρ →
      ∫ w : ℂ, H w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) = 0)
    {x : ℂ} (hx : b.rOut + dist x q0 < ρ) :
    (fderiv ℝ (moll b H) x 1 + Complex.I * fderiv ℝ (moll b H) x Complex.I) / 2 = 0 := by
  set φ : ℂ → ℂ := fun s => psi b (x - s) with hφ
  have hφs : ∀ s, s ∉ Metric.closedBall x b.rOut → φ s = 0 := by
    intro s hs
    apply psi_eq_zero
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hs
    exact (not_le.mp hs).le
  have hφc : ContDiff ℝ (↑(⊤ : ℕ∞)) φ :=
    (psi_contDiff b).comp (contDiff_const.sub contDiff_id)
  have hφK : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall x b.rOut) hφs
  have hφt : tsupport φ ⊆ Metric.ball q0 ρ := by
    refine (closure_minimal ?_ Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball' hx)
    intro s hs
    exact Classical.byContradiction fun hns => hs (hφs s hns)
  have hw := hweak φ hφc hφK hφt
  have hint1 : Integrable (fun t => H t * fderiv ℝ (psi b) (x - t) 1) volume := by
    have := ((psi_hasCompactSupport b).fderiv (𝕜 := ℝ)).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) (hH.locallyIntegrable (μ := volume))
      ((psi_contDiff b).continuous_fderiv (by exact_mod_cast le_top)) x
    simpa [ContinuousLinearMap.precompR_apply] using this.apply_continuousLinearMap 1
  have hintI : Integrable (fun t => H t * fderiv ℝ (psi b) (x - t) Complex.I) volume := by
    have := ((psi_hasCompactSupport b).fderiv (𝕜 := ℝ)).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) (hH.locallyIntegrable (μ := volume))
      ((psi_contDiff b).continuous_fderiv (by exact_mod_cast le_top)) x
    simpa [ContinuousLinearMap.precompR_apply] using this.apply_continuousLinearMap Complex.I
  have hrw : (fun w => H w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2)) =
      fun w => (-(1 / 2 : ℂ)) * (H w * fderiv ℝ (psi b) (x - w) 1)
        + (-(Complex.I / 2)) * (H w * fderiv ℝ (psi b) (x - w) Complex.I) := by
    funext w
    rw [hφ, fderiv_psi_reflect, fderiv_psi_reflect]
    ring
  rw [hrw, integral_add (hint1.const_mul _) (hintI.const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [moll_fderiv_apply b hH, moll_fderiv_apply b hH]
  linear_combination (-1 : ℂ) * hw

/-- (C) The mollification is complex-differentiable at every `x` with `rOut + dist x q0 < ρ`. -/
theorem moll_differentiableAt (b : ContDiffBump (0 : ℂ)) {H : ℂ → ℂ} {q0 : ℂ} {ρ : ℝ}
    (hH : Continuous H)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball q0 ρ →
      ∫ w : ℂ, H w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) = 0)
    {x : ℂ} (hx : b.rOut + dist x q0 < ρ) :
    DifferentiableAt ℂ (moll b H) x :=
  differentiableAt_of_dbar_eq_zero (moll_hasFDerivAt b hH x).differentiableAt
    (moll_dbar_eq_zero b hH hweak hx)

/-- The mollification in Mathlib's `lsmul` form (bump on the left). -/
theorem moll_eq_lsmul (b : ContDiffBump (0 : ℂ)) (H : ℂ → ℂ) (y : ℂ) :
    moll b H y = convolution (b.normed volume) H (ContinuousLinearMap.lsmul ℝ ℝ) volume y := by
  rw [moll, convolution_eq_swap, convolution_def]
  congr 1
  funext t
  simp [psi, Complex.real_smul, mul_comm]

theorem moll_close (b : ContDiffBump (0 : ℂ)) {H : ℂ → ℂ} (hH : Continuous H) {y : ℂ} {ε : ℝ}
    (hy : ∀ z ∈ Metric.ball y b.rOut, dist (H z) (H y) ≤ ε) :
    dist (moll b H y) (H y) ≤ ε := by
  rw [moll_eq_lsmul]
  exact ContDiffBump.dist_normed_convolution_le hH.aestronglyMeasurable hy

/-- (D) Cauchy representation of `H` on a disk whose closure sits inside the ball. -/
theorem cauchy_rep {H : ℂ → ℂ} {q0 : ℂ} {ρ : ℝ} (hH : Continuous H)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball q0 ρ →
      ∫ w : ℂ, H w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) = 0)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hcR : R + dist c q0 < ρ) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    (2 * ↑Real.pi * Complex.I)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • H z) = H w := by
  set m : ℝ := ρ - R - dist c q0 with hm
  have hm0 : 0 < m := by linarith
  set s : ℝ := dist w c with hs
  have hsR : s < R := hw
  set A : ℝ := ‖(2 * ↑Real.pi * Complex.I)⁻¹‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  set K0 : ℝ := 1 + A * (2 * Real.pi * R * (R - s)⁻¹) with hK0
  have hRs : 0 < R - s := by linarith
  have hK0p : 0 < K0 := by
    have : 0 ≤ A * (2 * Real.pi * R * (R - s)⁻¹) := by positivity
    rw [hK0]
    exact add_pos_of_pos_of_nonneg one_pos this
  have hzw : ∀ z ∈ Metric.sphere c R, R - s ≤ ‖z - w‖ := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have h1 := dist_triangle z w c
    have h2 : dist z w = ‖z - w‖ := dist_eq_norm z w
    linarith
  have hcont : ContinuousOn (fun z => (z - w)⁻¹) (Metric.sphere c R) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
    intro z hz
    have := hzw z hz
    intro h0
    have h0' : z - w = 0 := h0
    rw [h0', norm_zero] at this
    linarith
  have key : ∀ ε : ℝ, 0 < ε →
      dist ((2 * ↑Real.pi * Complex.I)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • H z)) (H w) ≤ ε * K0 := by
    intro ε hε
    have huc : UniformContinuousOn H (Metric.closedBall c (R + m)) :=
      (isCompact_closedBall c (R + m)).uniformContinuousOn_of_continuous hH.continuousOn
    obtain ⟨η, hη, hηH⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    set r : ℝ := min η m / 2 with hr
    have hr0 : 0 < r := by positivity
    have hrη : r < η := by
      have := min_le_left η m
      linarith
    have hrm : r < m := by
      have := min_le_right η m
      linarith
    let b : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
    have hclose : ∀ y ∈ Metric.closedBall c R, dist (moll b H y) (H y) ≤ ε := by
      intro y hy
      apply moll_close b hH
      intro z hz
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball] at hz
      have hz' : z ∈ Metric.closedBall c (R + m) := by
        rw [Metric.mem_closedBall]
        have := dist_triangle z y c
        change dist z y < r at hz
        linarith
      have hy' : y ∈ Metric.closedBall c (R + m) := by
        rw [Metric.mem_closedBall]
        linarith
      exact (hηH z hz' y hy' (by change dist z y < r at hz; linarith)).le
    have hdiff : DifferentiableOn ℂ (moll b H) (Metric.closedBall c R) := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      refine (moll_differentiableAt b hH hweak ?_).differentiableWithinAt
      have := dist_triangle y c q0
      change r + dist y q0 < ρ
      linarith
    have hdcc : DiffContOnCl ℂ (moll b H) (Metric.ball c R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c hR.ne']
      exact hdiff
    have hcauchy := hdcc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
    have hmcont : Continuous (moll b H) :=
      continuous_iff_continuousAt.2 fun x => (moll_hasFDerivAt b hH x).continuousAt
    have hci1 : CircleIntegrable (fun z => (z - w)⁻¹ • H z) c R :=
      ContinuousOn.circleIntegrable hR.le (hcont.smul hH.continuousOn)
    have hci2 : CircleIntegrable (fun z => (z - w)⁻¹ • moll b H z) c R :=
      ContinuousOn.circleIntegrable hR.le (hcont.smul hmcont.continuousOn)
    have hbound : ‖∮ z in C(c, R), ((z - w)⁻¹ • H z - (z - w)⁻¹ • moll b H z)‖ ≤
        2 * Real.pi * R * ((R - s)⁻¹ * ε) := by
      apply circleIntegral.norm_integral_le_of_norm_le_const hR.le
      intro z hz
      rw [← smul_sub, norm_smul, norm_inv]
      have h1 : ‖z - w‖⁻¹ ≤ (R - s)⁻¹ := inv_anti₀ hRs (hzw z hz)
      have h2 : ‖H z - moll b H z‖ ≤ ε := by
        rw [← dist_eq_norm, dist_comm]
        exact hclose z (Metric.sphere_subset_closedBall hz)
      exact mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.mpr hRs.le)
    have hwc : w ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hw
    calc dist ((2 * ↑Real.pi * Complex.I)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • H z)) (H w)
        ≤ dist ((2 * ↑Real.pi * Complex.I)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • H z))
            ((2 * ↑Real.pi * Complex.I)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • moll b H z))
          + dist (moll b H w) (H w) := by
            rw [hcauchy]; exact dist_triangle _ _ _
      _ ≤ A * (2 * Real.pi * R * ((R - s)⁻¹ * ε)) + ε := by
            gcongr
            · rw [dist_eq_norm, ← smul_sub, ← circleIntegral.integral_sub hci1 hci2, norm_smul]
              exact mul_le_mul_of_nonneg_left hbound hA0
            · exact hclose w hwc
      _ = ε * K0 := by rw [hK0]; ring
  apply eq_of_forall_dist_le
  intro δ hδ
  have := key (δ / K0) (div_pos hδ hK0p)
  rwa [div_mul_cancel₀ _ hK0p.ne'] at this

/-- Theorem dbar_weyl1177 (TARGET (W1) and (W2)). -/
theorem dbar_weyl1177 (H : ℂ → ℂ) (q0 : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hH : Continuous H)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball q0 ρ →
      ∫ w : ℂ, H w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) = 0) :
    DifferentiableOn ℂ H (Metric.ball q0 ρ) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞)) H (Metric.ball q0 ρ) := by
  have hW1 : DifferentiableOn ℂ H (Metric.ball q0 ρ) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    set d : ℝ := ρ - dist x q0 with hd
    have hd0 : 0 < d := by linarith
    set R' : NNReal := ⟨d / 2, by positivity⟩ with hR'
    have hR'0 : (0 : NNReal) < R' := by
      rw [← NNReal.coe_lt_coe]
      change (0 : ℝ) < d / 2
      positivity
    have hci : CircleIntegrable H x (R' : ℝ) :=
      ContinuousOn.circleIntegrable R'.coe_nonneg hH.continuousOn
    have hG := (hasFPowerSeriesOn_cauchy_integral hci hR'0).hasFPowerSeriesAt.differentiableAt
    have heq : (fun w => (2 * ↑Real.pi * Complex.I)⁻¹ • ∮ z in C(x, (R' : ℝ)), (z - w)⁻¹ • H z)
        =ᶠ[nhds x] H := by
      filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < (R' : ℝ) from hR'0)] with w hw
      refine cauchy_rep hH hweak (show (0 : ℝ) < (R' : ℝ) from hR'0) ?_ hw
      change d / 2 + dist x q0 < ρ
      linarith
    exact (heq.differentiableAt_iff.mp hG).differentiableWithinAt
  exact ⟨hW1, (hW1.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ⟩

end KerRealPlanarDbarWeyl1177
