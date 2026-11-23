import KerRealCenteredAngular845

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace KerRealCenteredPompeiu845

/-- Counterclockwise contour normalization, with the literal circle parametrization. -/
theorem circle_kernel_angular (Q : ℂ → ℂ) (a : ℂ) (B : ℝ) (hB : 0 < B) :
    circleIntegral (fun w : ℂ => (w-a)⁻¹ * Q w) a B =
      Complex.I * (∫ θ : ℝ in (0)..(2 * Real.pi),
        Q (a + (B : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only
  rw [deriv_circleMap]
  simp only [circleMap, zero_add, add_sub_cancel_left, smul_eq_mul]
  have hn : (B : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hB.ne') (Complex.exp_ne_zero _)
  field_simp
  <;> ring

/-- Oriented annulus-to-area identity, before taking the inner-radius limit. -/
theorem log_annulus_area (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q) (a : ℂ) (s t : ℝ) :
    (∫ θ : ℝ in (0)..(2 * Real.pi), Q (a + Complex.exp ((t : ℂ) + θ * Complex.I))) -
    (∫ θ : ℝ in (0)..(2 * Real.pi), Q (a + Complex.exp ((s : ℂ) + θ * Complex.I))) =
      2 * ((∫ w : ℂ in Metric.ball a (Real.exp t), (w-a)⁻¹ * dbar Q w) -
        (∫ w : ℂ in Metric.ball a (Real.exp s), (w-a)⁻¹ * dbar Q w)) := by
  rw [kernel_disk_radial (dbar Q) (continuous_dbar Q hQ) a _ (Real.exp_pos t),
    kernel_disk_radial (dbar Q) (continuous_dbar Q hQ) a _ (Real.exp_pos s)]
  rw [intervalIntegral.integral_interval_sub_left
    ((continuous_angularSource (dbar Q) (continuous_dbar Q hQ) a).intervalIntegrable 0 _)
    ((continuous_angularSource (dbar Q) (continuous_dbar Q hQ) a).intervalIntegrable 0 _)]
  exact log_annulus_radial Q hQ a s t

theorem centered_pompeiu (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q) (a : ℂ)
    (B : ℝ) (hB : 0 < B) :
    IntegrableOn (fun w : ℂ => (w-a)⁻¹ *
      ((fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2)) (Metric.ball a B) ∧
    Q a = (((2*Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ theta : ℝ in (0)..(2*Real.pi),
        Q (a + (B : ℂ)*Complex.exp ((theta : ℂ)*Complex.I)))) -
      (Real.pi : ℂ)⁻¹ * (∫ w : ℂ in Metric.ball a B,
        (w-a)⁻¹ * ((fderiv ℝ Q w 1 + Complex.I*fderiv ℝ Q w Complex.I)/2)) := by
  refine ⟨area_integrableOn Q hQ a B hB, ?_⟩
  let A : ℝ → ℂ := fun s => ∫ θ : ℝ in (0)..(2 * Real.pi),
    Q (a + Complex.exp ((s : ℂ) + θ * Complex.I))
  let R : ℝ → ℂ := fun b => ∫ r : ℝ in (0)..b, angularSource (dbar Q) a r
  have hg := continuous_angularSource (dbar Q) (continuous_dbar Q hQ) a
  have hc : Continuous R := intervalIntegral.continuous_primitive (fun x y => hg.intervalIntegrable x y) 0
  have hR0 : R 0 = 0 := by simp [R]
  have hann (s : ℝ) : A (Real.log B) - A s = 2 * (R B - R (Real.exp s)) := by
    have h := log_annulus_radial Q hQ a s (Real.log B)
    rw [Real.exp_log hB] at h
    change A (Real.log B) - A s = _ at h
    rw [← intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable 0 B) (hg.intervalIntegrable 0 (Real.exp s))] at h
    exact h
  have hL := (tendsto_const_nhds (x := A (Real.log B))).sub
    (KerRealPompeiuPointEvaluation792.log_angular_integral_tendsto_center Q hQ.continuous a)
  have hR : Filter.Tendsto (fun s : ℝ => 2 * (R B - R (Real.exp s))) Filter.atBot
      (nhds (2 * R B)) := by
    have h := (tendsto_const_nhds (x := R B)).sub (hc.continuousAt.tendsto.comp Real.tendsto_exp_atBot)
    simpa only [hR0, sub_zero] using h.const_mul (2 : ℂ)
  have heq : A (Real.log B) - (2 * Real.pi) • Q a = 2 * R B :=
    tendsto_nhds_unique hL (hR.congr' (Filter.Eventually.of_forall fun s => (hann s).symm))
  have harea : R B = ∫ w : ℂ in Metric.ball a B, (w-a)⁻¹ * dbar Q w :=
    (kernel_disk_radial (dbar Q) (continuous_dbar Q hQ) a B hB).symm
  have hout : A (Real.log B) = ∫ θ : ℝ in (0)..(2 * Real.pi),
      Q (a + (B : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    simp only [A, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hB]
  rw [hout, harea, Complex.real_smul] at heq
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change Q a = _ - (Real.pi : ℂ)⁻¹ * (∫ w : ℂ in Metric.ball a B, (w-a)⁻¹ * dbar Q w)
  push_cast at heq ⊢
  apply eq_of_sub_eq_zero
  calc
    _ = -(2 * (Real.pi : ℂ))⁻¹ *
      ((∫ θ : ℝ in (0)..(2 * Real.pi),
        Q (a + (B : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
          (2 * (Real.pi : ℂ)) * Q a -
          2 * (∫ w : ℂ in Metric.ball a B, (w-a)⁻¹ * dbar Q w)) := by
      field_simp [hp]
      <;> ring
    _ = 0 := by rw [heq]; ring

end KerRealCenteredPompeiu845
