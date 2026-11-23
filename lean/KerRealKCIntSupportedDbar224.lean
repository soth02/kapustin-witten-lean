import KerRealCauchyTransformRightInverse849
import KerRealKCIntSchur223
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealKCIntSupportedDbar224
open MeasureTheory
open scoped ENNReal ContDiff

theorem pompeiu224 (Q : ℂ → ℂ) (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) Q)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hsupp : ∀ w : ℂ, ρ ≤ ‖w-c‖ → Q w = 0) (a : ℂ) :
    Integrable (fun w : ℂ => (w-a)⁻¹ *
      ((fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2)) ∧
    Q a = -(Real.pi : ℂ)⁻¹ * (∫ w : ℂ, (w-a)⁻¹ *
      ((fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2)) := by
  apply KerRealCauchyTransformRightInverse849.supported_pompeiu
    Set.univ isOpen_univ (fun p : ℂ × ℝ => Q p.1) (‖c‖+ρ)
    (by have := norm_nonneg c; linarith)
    (hQ.comp contDiff_fst).contDiffOn _ a 0 (Set.mem_univ _)
  intro w t ht hw
  apply hsupp w
  have hn := norm_sub_norm_le w c
  linarith

theorem derivative_exterior224 (Q : ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (hsupp : ∀ w : ℂ, ρ ≤ ‖w-c‖ → Q w = 0)
    (w : ℂ) (hw : ρ < ‖w-c‖) : fderiv ℝ Q w = 0 := by
  have ho : IsOpen {z : ℂ | ρ < ‖z-c‖} :=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
  have he : Q =ᶠ[nhds w] (fun _ => (0 : ℂ)) := by
    filter_upwards [ho.mem_nhds hw] with z hz
    exact hsupp z hz.le
  simpa only [fderiv_const] using he.fderiv_eq (𝕜 := ℝ)

theorem restrict_kernel224 (Q : ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (hsupp : ∀ w : ℂ, ρ ≤ ‖w-c‖ → Q w = 0) (a : ℂ) :
    (∫⁻ w, ENNReal.ofReal ‖(w-a)⁻¹ *
      ((fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2)‖) =
    ∫⁻ w in Metric.ball c ρ, ENNReal.ofReal
      ‖(fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2‖ *
        ENNReal.ofReal (‖w-a‖⁻¹) := by
  rw [← lintegral_indicator measurableSet_ball]
  apply lintegral_congr_ae
  have hae : ∀ᵐ w : ℂ, w ∉ Metric.sphere c ρ := by
    apply ae_iff.mpr
    simpa using (Measure.addHaar_sphere volume c ρ)
  filter_upwards [hae] with w hw
  by_cases hb : w ∈ Metric.ball c ρ
  · rw [Set.indicator_of_mem hb, norm_mul, norm_inv,
      ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)), mul_comm]
  · rw [Set.indicator_of_not_mem hb]
    have hn : ρ < ‖w-c‖ := by
      simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hb
      have hne : ‖w-c‖ ≠ ρ := by simpa only [Metric.mem_sphere, dist_eq_norm] using hw
      exact lt_of_le_of_ne hb (Ne.symm hne)
    rw [derivative_exterior224 Q c ρ hsupp w hn]
    simp

theorem supported_dbar_L2_224 (Q : ℂ → ℂ) (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) Q)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hsupp : ∀ w : ℂ, ρ ≤ ‖w - c‖ → Q w = 0) :
    ∫⁻ ζ in Metric.ball c ρ, ENNReal.ofReal (‖Q ζ‖ ^ 2) ≤
      ENNReal.ofReal (16 * ρ ^ 2) * ∫⁻ ζ in Metric.ball c ρ,
        ENNReal.ofReal (‖(fderiv ℝ Q ζ 1 + Complex.I * fderiv ℝ Q ζ Complex.I) / 2‖ ^ 2) := by
  let g : ℂ → ℂ := fun w => (fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2
  have hg : Continuous g := by
    exact (((hQ.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (continuous_const.mul ((hQ.continuous_fderiv (by simp)).clm_apply continuous_const))).div_const 2
  have hp (a : ℂ) : ENNReal.ofReal ‖Q a‖ ≤ ENNReal.ofReal (Real.pi⁻¹) *
      ∫⁻ w in Metric.ball c ρ, ENNReal.ofReal ‖g w‖ * ENNReal.ofReal (‖w-a‖⁻¹) := by
    obtain ⟨hi, he⟩ := pompeiu224 Q hQ c ρ hρ hsupp a
    have hn : ‖Q a‖ ≤ Real.pi⁻¹ * ∫ w : ℂ, ‖(w-a)⁻¹ * g w‖ := by
      rw [he, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    apply (ENNReal.ofReal_le_ofReal hn).trans_eq
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_norm_eq_lintegral_enorm hi]
    congr 1
    simpa only [ofReal_norm_eq_enorm] using restrict_kernel224 Q c ρ hsupp a
  have hp2 (a : ℂ) : ENNReal.ofReal (‖Q a‖^2) ≤ ENNReal.ofReal (Real.pi⁻¹^2) *
      (∫⁻ w in Metric.ball c ρ, ENNReal.ofReal ‖g w‖ * ENNReal.ofReal (‖w-a‖⁻¹))^2 := by
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), mul_pow,
      ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)] using pow_le_pow_left' (hp a) 2
  calc
    _ ≤ ∫⁻ a in Metric.ball c ρ, ENNReal.ofReal (Real.pi⁻¹^2) *
        (∫⁻ w in Metric.ball c ρ, ENNReal.ofReal ‖g w‖ * ENNReal.ofReal (‖w-a‖⁻¹))^2 :=
      lintegral_mono hp2
    _ = ENNReal.ofReal (Real.pi⁻¹^2) * ∫⁻ a in Metric.ball c ρ,
        (∫⁻ w in Metric.ball c ρ, ENNReal.ofReal ‖g w‖ * ENNReal.ofReal (‖w-a‖⁻¹))^2 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Real.pi⁻¹^2) * (ENNReal.ofReal (16*Real.pi^2*ρ^2) *
        ∫⁻ w in Metric.ball c ρ, (ENNReal.ofReal ‖g w‖)^2) :=
      mul_le_mul_left' (KerRealKCIntSchur223.ball_schur223 c ρ hρ _ hg.norm.measurable.ennreal_ofReal) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hc : Real.pi⁻¹^2 * (16*Real.pi^2*ρ^2) = 16*ρ^2 := by
        field_simp
        <;> ring
      rw [hc]
      congr 1
      apply lintegral_congr
      intro w
      exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

theorem supported_dbar_L2_224_consumer (Q : ℂ → ℂ)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) Q) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hsupp : ∀ w : ℂ, ρ ≤ ‖w-c‖ → Q w = 0) :
    ∫⁻ ζ in Metric.ball c ρ, ENNReal.ofReal (‖Q ζ‖ ^ 2) ≤
      ENNReal.ofReal (16 * ρ ^ 2) * ∫⁻ ζ in Metric.ball c ρ,
        ENNReal.ofReal (‖(fderiv ℝ Q ζ 1 + Complex.I * fderiv ℝ Q ζ Complex.I) / 2‖ ^ 2) :=
  supported_dbar_L2_224 Q hQ c ρ hρ hsupp
end KerRealKCIntSupportedDbar224
