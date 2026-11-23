import KerRealLocal820KernelIntegral835
import KerRealPompeiuPointEvaluation792
import KerRealPompeiuCircleLimit792
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace KerRealCenteredPompeiu845

/-- The real Cauchy--Riemann derivative, with the plus sign and factor 1/2. -/
noncomputable def dbar (Q : ℂ → ℂ) (w : ℂ) : ℂ :=
  (fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I) / 2

theorem continuous_dbar (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q) : Continuous (dbar Q) := by
  have h := hQ.continuous_fderiv le_rfl
  exact ((h.clm_apply continuous_const).add
    (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

/-- A continuous coefficient times the locally integrable kernel is genuinely integrable. -/
theorem kernel_mul_integrableOn (g : ℂ → ℂ) (hg : Continuous g)
    (a : ℂ) (B : ℝ) (hB : 0 < B) :
    IntegrableOn (fun w : ℂ => (w-a)⁻¹ * g w) (Metric.ball a B) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall a B).exists_bound_of_continuousOn hg.continuousOn
  have hi := KerRealLocal820KernelIntegral835.inverse_integrableOn_ball a B hB
  have hb : ∀ᵐ w ∂(volume.restrict (Metric.ball a B)), ‖g w‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact hM w (Metric.ball_subset_closedBall hw)
  simpa only [mul_comm] using hi.bdd_mul' hg.aestronglyMeasurable hb

theorem area_integrableOn (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q)
    (a : ℂ) (B : ℝ) (hB : 0 < B) :
    IntegrableOn (fun w : ℂ => (w-a)⁻¹ *
      ((fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2)) (Metric.ball a B) :=
  kernel_mul_integrableOn (dbar Q) (continuous_dbar Q hQ) a B hB

/-- The quantitative omitted-disk estimate uses the accepted 2*pi*r mass. -/
theorem inner_disk_bound (g : ℂ → ℂ) (a : ℂ) (r M : ℝ) (hr : 0 < r)
    (hM : ∀ w ∈ Metric.ball a r, ‖g w‖ ≤ M) :
    ‖∫ w : ℂ in Metric.ball a r, (w-a)⁻¹ * g w‖ ≤ M * (2 * Real.pi * r) := by
  have hi := KerRealLocal820KernelIntegral835.inverse_integrableOn_ball a r hr
  have hb : ∀ᵐ w ∂(volume.restrict (Metric.ball a r)),
      ‖(w-a)⁻¹ * g w‖ ≤ M * ‖(w-a)⁻¹‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM w hw) (norm_nonneg _)
  calc
    _ ≤ ∫ w : ℂ in Metric.ball a r, M * ‖(w-a)⁻¹‖ :=
      norm_integral_le_of_norm_le (hi.norm.const_mul M) hb
    _ = M * (2 * Real.pi * r) := by
      rw [integral_const_mul, KerRealLocal820KernelIntegral835.integral_norm_inverse_ball a r hr]

/-- Every real-linear complex jet has this coordinate expansion. -/
theorem jet_expand (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [map_add]
  have hr : L (v.re : ℂ) = (v.re : ℂ) * L 1 := by
    simpa only [Complex.real_smul, mul_one] using L.map_smul v.re (1 : ℂ)
  have hi : L ((v.im : ℂ) * Complex.I) = (v.im : ℂ) * L Complex.I := by
    simpa only [Complex.real_smul] using L.map_smul v.im Complex.I
  rw [hr, hi]

theorem jet_green (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    Complex.I * L v - L (Complex.I * v) =
      2 * Complex.I * ((L 1 + Complex.I * L Complex.I)/2) * star v := by
  rw [jet_expand L v, jet_expand L (Complex.I * v)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Chain rule for the actual nonsingular function supplied to log-annulus Green. -/
theorem fderiv_log_chart (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q) (a z v : ℂ) :
    fderiv ℝ (fun u : ℂ => Q (a + Complex.exp u)) z v =
      fderiv ℝ Q (a + Complex.exp z) (Complex.exp z * v) := by
  have hid : HasFDerivAt (fun u : ℂ => u) (ContinuousLinearMap.id ℝ ℂ) z :=
    hasFDerivAt_id z
  have he := (hid.cexp).const_add a
  have hc := ((hQ.differentiable le_rfl) (a + Complex.exp z)).hasFDerivAt.comp z he
  change fderiv ℝ (Q ∘ (fun u : ℂ => a + Complex.exp u)) z v = _
  rw [hc.fderiv]
  simp

theorem log_green_integrand (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q) (a z : ℂ) :
    Complex.I * fderiv ℝ (fun u : ℂ => Q (a + Complex.exp u)) z 1 -
      fderiv ℝ (fun u : ℂ => Q (a + Complex.exp u)) z Complex.I =
    2 * Complex.I * dbar Q (a + Complex.exp z) * star (Complex.exp z) := by
  rw [fderiv_log_chart Q hQ, fderiv_log_chart Q hQ, mul_one, mul_comm _ Complex.I]
  exact jet_green (fderiv ℝ Q (a + Complex.exp z)) (Complex.exp z)

/-- The accepted Green identity now has its literal dbar source, with factor 2i. -/
theorem log_annulus_dbar (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q) (a : ℂ) (s t : ℝ) :
    Complex.I * (∫ θ : ℝ in (0)..(2 * Real.pi),
      Q (a + Complex.exp ((t : ℂ) + θ * Complex.I))) -
    Complex.I * (∫ θ : ℝ in (0)..(2 * Real.pi),
      Q (a + Complex.exp ((s : ℂ) + θ * Complex.I))) =
    ∫ x : ℝ in s..t, ∫ θ : ℝ in (0)..(2 * Real.pi),
      2 * Complex.I * dbar Q (a + Complex.exp ((x : ℂ) + θ * Complex.I)) *
        star (Complex.exp ((x : ℂ) + θ * Complex.I)) := by
  have h := KerRealPompeiuPointEvaluation792.log_annulus_green Q hQ a s t
  simp only [smul_eq_mul] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro θ hθ
  exact log_green_integrand Q hQ a _

end KerRealCenteredPompeiu845
