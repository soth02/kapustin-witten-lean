import KerRealLocal820KernelIntegral835
import KerRealKCIntWeightedCS223
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntSchur223
open MeasureTheory
open scoped ENNReal

theorem kernel_mass223 (c a : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : a ∈ Metric.ball c ρ) :
    (∫⁻ z in Metric.ball c ρ, ENNReal.ofReal (‖z-a‖⁻¹)) ≤
      ENNReal.ofReal (4 * Real.pi * ρ) := by
  have hs : Metric.ball c ρ ⊆ Metric.ball a (2*ρ) := by
    apply Metric.ball_subset_ball'
    have h := Metric.mem_ball.mp ha
    rw [dist_comm] at h
    linarith
  calc
    _ ≤ ∫⁻ z in Metric.ball a (2*ρ), ENNReal.ofReal (‖z-a‖⁻¹) :=
      lintegral_mono_set hs
    _ = ENNReal.ofReal (4 * Real.pi * ρ) := by
      simpa only [norm_inv, show 2 * Real.pi * (2*ρ) = 4 * Real.pi * ρ by ring] using
        KerRealLocal820KernelIntegral835.lintegral_norm_inverse_ball a (2*ρ) (by linarith)

theorem ball_schur223 (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ζ0 in Metric.ball c ρ,
        (∫⁻ ζ in Metric.ball c ρ, F ζ * ENNReal.ofReal (‖ζ - ζ0‖⁻¹)) ^ 2 ≤
      ENNReal.ofReal (16 * Real.pi ^ 2 * ρ ^ 2) * ∫⁻ ζ in Metric.ball c ρ, F ζ ^ 2 := by
  let μ : Measure ℂ := volume.restrict (Metric.ball c ρ)
  let C : ℝ≥0∞ := ENNReal.ofReal (4 * Real.pi * ρ)
  have hk (a : ℂ) : Measurable (fun z : ℂ => ENNReal.ofReal (‖z-a‖⁻¹)) :=
    ((measurable_id.sub measurable_const).norm.inv).ennreal_ofReal
  have hmass (a : ℂ) (ha : a ∈ Metric.ball c ρ) :
      (∫⁻ z, ENNReal.ofReal (‖z-a‖⁻¹) ∂μ) ≤ C := kernel_mass223 c a ρ hρ ha
  have hswap :
      (∫⁻ a, ∫⁻ z, F z ^ 2 * ENNReal.ofReal (‖z-a‖⁻¹) ∂μ ∂μ) =
      ∫⁻ z, ∫⁻ a, F z ^ 2 * ENNReal.ofReal (‖z-a‖⁻¹) ∂μ ∂μ := by
    apply lintegral_lintegral_swap
    exact ((hF.comp measurable_snd).pow_const 2 |>.mul
      ((measurable_snd.sub measurable_fst).norm.inv.ennreal_ofReal)).aemeasurable
  calc
    _ ≤ ∫⁻ a in Metric.ball c ρ, C *
        (∫⁻ z, F z ^ 2 * ENNReal.ofReal (‖z-a‖⁻¹) ∂μ) := by
      apply setLIntegral_mono' measurableSet_ball
      intro a ha
      exact (KerRealKCIntWeightedCS223.lintegral_weighted_cs223 μ F _
        hF.aemeasurable (hk a).aemeasurable).trans (mul_le_mul_right' (hmass a ha) _)
    _ = C * (∫⁻ a, ∫⁻ z, F z ^ 2 * ENNReal.ofReal (‖z-a‖⁻¹) ∂μ ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = C * (∫⁻ z, ∫⁻ a, F z ^ 2 * ENNReal.ofReal (‖z-a‖⁻¹) ∂μ ∂μ) := by rw [hswap]
    _ ≤ C * (∫⁻ z in Metric.ball c ρ, F z ^ 2 * C) := by
      apply mul_le_mul_left'
      apply setLIntegral_mono' measurableSet_ball
      intro z hz
      have hm : Measurable (fun a : ℂ => ENNReal.ofReal (‖z-a‖⁻¹)) :=
        ((measurable_const.sub measurable_id).norm.inv.ennreal_ofReal)
      rw [lintegral_const_mul _ hm]
      apply mul_le_mul_left'
      simpa only [norm_sub_rev] using hmass z hz
    _ = ENNReal.ofReal (16 * Real.pi ^ 2 * ρ ^ 2) *
        ∫⁻ z in Metric.ball c ρ, F z ^ 2 := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hC : C * C = ENNReal.ofReal (16 * Real.pi ^ 2 * ρ ^ 2) := by
        dsimp [C]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      calc
        _ = (C*C) * (∫⁻ z in Metric.ball c ρ, F z ^ 2) := by
          dsimp [C]
          ring_nf
        _ = _ := by rw [hC]

theorem ball_schur223_consumer (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ a in Metric.ball c ρ,
        (∫⁻ z in Metric.ball c ρ, F z * ENNReal.ofReal (‖z-a‖⁻¹)) ^ 2 ≤
      ENNReal.ofReal (16 * Real.pi ^ 2 * ρ ^ 2) *
        ∫⁻ z in Metric.ball c ρ, F z ^ 2 := ball_schur223 c ρ hρ F hF

end KerRealKCIntSchur223
