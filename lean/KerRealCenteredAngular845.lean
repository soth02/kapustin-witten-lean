import KerRealCenteredPolar845

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace KerRealCenteredPompeiu845

noncomputable def angularSource (g : ℂ → ℂ) (a : ℂ) (r : ℝ) : ℂ :=
  ∫ θ : ℝ in (0)..(2 * Real.pi), radialSource g a r θ

theorem continuous_angularSource (g : ℂ → ℂ) (hg : Continuous g) (a : ℂ) :
    Continuous (angularSource g a) := by
  have h : Continuous (fun r : ℝ => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), radialSource g a r θ) :=
    continuous_parametric_integral_of_continuous
    (continuous_radialSource g hg a) (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi)))
  have he (r : ℝ) : angularSource g a r =
      ∫ θ in Icc (0 : ℝ) (2 * Real.pi), radialSource g a r θ := by
    rw [angularSource, intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc]
  change Continuous (fun r : ℝ => angularSource g a r)
  simpa only [he] using h

theorem radialSource_periodic (g : ℂ → ℂ) (a : ℂ) (r : ℝ) :
    Function.Periodic (radialSource g a r) (2 * Real.pi) := by
  intro θ
  have hp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.exp_mul_I_periodic (θ : ℂ)
  simp only [radialSource, Complex.exp_neg, hp]

theorem angularSource_shift (g : ℂ → ℂ) (a : ℂ) (r : ℝ) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi, radialSource g a r θ) = angularSource g a r := by
  have h := (radialSource_periodic g a r).intervalIntegral_add_eq (-Real.pi) 0
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add, angularSource] using h

theorem kernel_disk_radial (g : ℂ → ℂ) (hg : Continuous g) (a : ℂ) (B : ℝ) (hB : 0 < B) :
    (∫ w : ℂ in Metric.ball a B, (w-a)⁻¹ * g w) =
      ∫ r : ℝ in (0)..B, angularSource g a r := by
  have ht : (fun v : ℂ => a + v) ⁻¹' Metric.ball a B = Metric.ball 0 B := by
    ext v
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have h := (measurePreserving_add_left (volume : Measure ℂ) a).setIntegral_preimage_emb
    (measurableEmbedding_addLeft a) (fun w : ℂ => (w-a)⁻¹ * g w) (Metric.ball a B)
  rw [ht] at h
  have he : (∫ v : ℂ in Metric.ball 0 B, v⁻¹ * g (a+v)) =
      ∫ w : ℂ in Metric.ball a B, (w-a)⁻¹ * g w := by
    simpa only [add_sub_cancel_left] using h
  rw [← he, kernel_disk_polar g hg a B hB]
  apply intervalIntegral.integral_congr
  intro r hr
  exact angularSource_shift g a r

/-- The logarithmic Green source is exp(s) times a continuous radial source. -/
theorem log_source_radial (g : ℂ → ℂ) (a : ℂ) (s θ : ℝ) :
    g (a + Complex.exp ((s : ℂ) + θ * Complex.I)) *
        star (Complex.exp ((s : ℂ) + θ * Complex.I)) =
      (Real.exp s : ℂ) * radialSource g a (Real.exp s) θ := by
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  simp only [radialSource, Complex.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  ring

theorem log_annulus_radial (Q : ℂ → ℂ) (hQ : ContDiff ℝ 1 Q) (a : ℂ) (s t : ℝ) :
    (∫ θ : ℝ in (0)..(2 * Real.pi),
      Q (a + Complex.exp ((t : ℂ) + θ * Complex.I))) -
    (∫ θ : ℝ in (0)..(2 * Real.pi),
      Q (a + Complex.exp ((s : ℂ) + θ * Complex.I))) =
    2 * (∫ r : ℝ in (Real.exp s)..(Real.exp t), angularSource (dbar Q) a r) := by
  have h := log_annulus_dbar Q hQ a s t
  have he (x θ : ℝ) :
      2 * Complex.I * dbar Q (a + Complex.exp ((x : ℂ) + θ * Complex.I)) *
        star (Complex.exp ((x : ℂ) + θ * Complex.I)) =
      (2 * Complex.I) * ((Real.exp x : ℂ) * radialSource (dbar Q) a (Real.exp x) θ) := by
    calc
      _ = (2 * Complex.I) * (dbar Q (a + Complex.exp ((x : ℂ) + θ * Complex.I)) *
          star (Complex.exp ((x : ℂ) + θ * Complex.I))) := by ring
      _ = _ := by rw [log_source_radial]
  simp_rw [he, intervalIntegral.integral_const_mul] at h
  have hs := intervalIntegral.integral_comp_smul_deriv
    (fun x (_hx : x ∈ uIcc s t) => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn (continuous_angularSource (dbar Q) (continuous_dbar Q hQ) a)
  have hs' : (∫ x : ℝ in s..t, (Real.exp x : ℂ) * angularSource (dbar Q) a (Real.exp x)) =
      ∫ r : ℝ in (Real.exp s)..(Real.exp t), angularSource (dbar Q) a r := by
    simpa only [Function.comp_def, Complex.real_smul] using hs
  change Complex.I * _ - Complex.I * _ =
    (2 * Complex.I) * (∫ x : ℝ in s..t, (Real.exp x : ℂ) * angularSource (dbar Q) a (Real.exp x)) at h
  rw [hs'] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc
    _ = Complex.I * _ - Complex.I * _ := by ring
    _ = _ := h
    _ = _ := by ring

end KerRealCenteredPompeiu845
