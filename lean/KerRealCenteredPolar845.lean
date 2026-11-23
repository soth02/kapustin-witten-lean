import KerRealCenteredPompeiuCore845
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace KerRealCenteredPompeiu845

noncomputable def radialSource (g : ℂ → ℂ) (a : ℂ) (r θ : ℝ) : ℂ :=
  Complex.exp (-((θ : ℂ) * Complex.I)) *
    g (a + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem continuous_radialSource (g : ℂ → ℂ) (hg : Continuous g) (a : ℂ) :
    Continuous (fun p : ℝ × ℝ => radialSource g a p.1 p.2) := by
  unfold radialSource
  fun_prop

theorem polar_symm_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]

theorem polar_source_cancel (g : ℂ → ℂ) (a : ℂ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    p.1 • ((Complex.polarCoord.symm p)⁻¹ * g (a + Complex.polarCoord.symm p)) =
      radialSource g a p.1 p.2 := by
  rw [polar_symm_exp]
  simp only [radialSource, Complex.real_smul, Complex.exp_neg, mul_inv_rev]
  have hr : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  ring

/-- This cancellation includes the disk's outer face via the indicator. -/
theorem polar_disk_indicator (g : ℂ → ℂ) (a : ℂ) (B : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ Complex.polarCoord.target) :
    p.1 • (Metric.ball (0 : ℂ) B).indicator
      (fun v : ℂ => v⁻¹ * g (a+v)) (Complex.polarCoord.symm p) =
      (Iio B ×ˢ (univ : Set ℝ)).indicator
        (fun q : ℝ × ℝ => radialSource g a q.1 q.2) p := by
  have hr : 0 < p.1 := hp.1
  have hn := (Complex.norm_polarCoord_symm p).trans (abs_of_pos hr)
  by_cases hb : p.1 < B
  · have hw : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) B := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hb
    have ht : p ∈ Iio B ×ˢ (univ : Set ℝ) := ⟨hb, mem_univ _⟩
    rw [indicator_of_mem hw, indicator_of_mem ht]
    exact polar_source_cancel g a p hr
  · have hw : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) B := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hb
    have ht : p ∉ Iio B ×ˢ (univ : Set ℝ) := fun h => hb h.1
    simp only [indicator_of_not_mem hw, indicator_of_not_mem ht, smul_zero]

theorem kernel_disk_polar (g : ℂ → ℂ) (hg : Continuous g) (a : ℂ) (B : ℝ) (hB : 0 < B) :
    (∫ v : ℂ in Metric.ball 0 B, v⁻¹ * g (a+v)) =
      ∫ r : ℝ in (0)..B, ∫ θ : ℝ in (-Real.pi)..Real.pi, radialSource g a r θ := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p : ℝ × ℝ in Complex.polarCoord.target,
        (Iio B ×ˢ (univ : Set ℝ)).indicator
          (fun q : ℝ × ℝ => radialSource g a q.1 q.2) p := by
      apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      exact fun p hp => polar_disk_indicator g a B p hp
    _ = ∫ p : ℝ × ℝ in Ioo (0 : ℝ) B ×ˢ Ioo (-Real.pi) Real.pi,
        radialSource g a p.1 p.2 := by
      rw [setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
      have hset : Complex.polarCoord.target ∩ (Iio B ×ˢ (univ : Set ℝ)) =
          Ioo (0 : ℝ) B ×ˢ Ioo (-Real.pi) Real.pi := by
        ext p
        simp only [Complex.polarCoord_target, mem_inter_iff, mem_prod, mem_Iio,
          mem_univ, and_true, mem_Ioi, mem_Ioo]
        tauto
      rw [hset]
    _ = ∫ r : ℝ in (0)..B, ∫ θ : ℝ in (-Real.pi)..Real.pi, radialSource g a r θ := by
      rw [Measure.volume_eq_prod, setIntegral_prod]
      · simp only [intervalIntegral.integral_of_le hB.le,
          intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),
          integral_Ioc_eq_integral_Ioo]
      · have hc : IntegrableOn (fun p : ℝ × ℝ => radialSource g a p.1 p.2)
            (Icc (0 : ℝ) B ×ˢ Icc (-Real.pi) Real.pi) :=
          (continuous_radialSource g hg a).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc :
            IsCompact (Icc (0 : ℝ) B ×ˢ Icc (-Real.pi) Real.pi))
        simpa only [Measure.volume_eq_prod] using
          hc.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

end KerRealCenteredPompeiu845
