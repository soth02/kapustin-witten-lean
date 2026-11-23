import KerRealKCIntCutoffDbar225
import KerRealKCIntSupportedDbar224

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntLocalCauchy225
open MeasureTheory KerRealStep5RowA7PompeiuZeroDisk789
open scoped ENNReal ContDiff

theorem cutoff_local_L2_225 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (g : ℂ → ℂ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (a ρ : ℝ) (hρ : 0 < ρ) :
    (∫⁻ ζ in Metric.ball (a : ℂ) (ρ / 2), ENNReal.ofReal (‖g ζ‖ ^ 2)) ≤
      ENNReal.ofReal (32 * ρ ^ 2) * (∫⁻ ζ in Metric.ball (a : ℂ) ρ,
          ENNReal.ofReal (‖(fderiv ℝ g ζ 1 + Complex.I * fderiv ℝ g ζ Complex.I) / 2‖ ^ 2)) +
        ENNReal.ofReal (32 * L ^ 2) *
          (∫⁻ ζ in Metric.ball (a : ℂ) ρ \ Metric.ball (a : ℂ) (ρ / 2), ENNReal.ofReal (‖g ζ‖ ^ 2)) := by
  let Q : ℂ → ℂ := fun w => (η (planeRadius a w / ρ) : ℂ) * g w
  let d : ℂ → ℂ := fun w => (fderiv ℝ g w 1 + Complex.I * fderiv ℝ g w Complex.I) / 2
  let A := Metric.ball (a : ℂ) ρ \ Metric.ball (a : ℂ) (ρ / 2)
  have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hχ := KerRealRadialCutoffSmooth218.radial_cutoff_contDiff218 η hη h1 a ρ hρ
  have hQ : ContDiff ℝ (∞ : WithTop ℕ∞) Q :=
    (Complex.ofRealCLM.contDiff.comp hχ).mul hg
  have hs : ∀ w : ℂ, ρ ≤ ‖w - (a : ℂ)‖ → Q w = 0 := by
    intro w hw
    have ht : 1 ≤ planeRadius a w / ρ := by
      rw [le_div_iff₀ hρ]
      simpa [planeRadius] using hw
    simp only [Q, h0 _ ht, Complex.ofReal_zero, zero_mul]
  have he := KerRealKCIntSupportedDbar224.supported_dbar_L2_224 Q hQ (a : ℂ) ρ hρ hs
  have hsmall : (∫⁻ w in Metric.ball (a : ℂ) (ρ/2), ENNReal.ofReal (‖g w‖^2)) ≤
      ∫⁻ w in Metric.ball (a : ℂ) ρ, ENNReal.ofReal (‖Q w‖^2) := by
    calc
      _ = ∫⁻ w in Metric.ball (a : ℂ) (ρ/2), ENNReal.ofReal (‖Q w‖^2) := by
        apply setLIntegral_congr_fun measurableSet_ball
        apply Filter.Eventually.of_forall
        intro w hw
        have hr : planeRadius a w / ρ ≤ 1/2 := by
          have hh : planeRadius a w < ρ/2 := by
            simpa [planeRadius, Metric.mem_ball, dist_eq_norm] using hw
          rw [div_le_iff₀ hρ]
          linarith
        simp only [Q, h1 _ hr, Complex.ofReal_one, one_mul]
      _ ≤ _ := lintegral_mono_set (Metric.ball_subset_ball (by linarith))
  have hdcont : Continuous d := by
    exact (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (continuous_const.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const))).div_const 2
  have hi : (∫⁻ w in Metric.ball (a : ℂ) ρ,
      ENNReal.ofReal (‖(fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2‖^2)) ≤
      ENNReal.ofReal 2 * (∫⁻ w in Metric.ball (a : ℂ) ρ, ENNReal.ofReal (‖d w‖^2)) +
      ENNReal.ofReal (2*(L/ρ)^2) * (∫⁻ w in A, ENNReal.ofReal (‖g w‖^2)) := by
    calc
      _ ≤ ∫⁻ w in Metric.ball (a : ℂ) ρ,
          ENNReal.ofReal 2 * ENNReal.ofReal (‖d w‖^2) +
          ENNReal.ofReal (2*(L/ρ)^2) * A.indicator (fun w => ENNReal.ofReal (‖g w‖^2)) w := by
        apply lintegral_mono
        intro w
        have hp := KerRealKCIntCutoffDbar225.cutoff_dbar_pointwise225 η L hη h1 hrange hd0 hL g hg a ρ hρ w
        have hind : 0 ≤ A.indicator (fun w => ‖g w‖^2) w := by
          by_cases hw : w ∈ A <;> simp [hw, sq_nonneg]
        apply (ENNReal.ofReal_le_ofReal hp).trans_eq
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        congr 2
        by_cases hw : w ∈ A <;> simp [A, hw]
      _ = _ := by
        rw [lintegral_add_left (measurable_const.mul (hdcont.norm.pow 2).measurable.ennreal_ofReal),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_indicator hA]
        rw [Set.inter_eq_left.mpr (show A ⊆ Metric.ball (a : ℂ) ρ from fun _ h => h.1)]
  have hc1 : (16*ρ^2)*2 = 32*ρ^2 := by ring
  have hc2 : (16*ρ^2)*(2*(L/ρ)^2) = 32*L^2 := by
    field_simp
    <;> ring
  calc
    _ ≤ _ := hsmall.trans he
    _ ≤ _ := mul_le_mul_left' hi (ENNReal.ofReal (16*ρ^2))
    _ = _ := by
      rw [mul_add, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hc1, hc2]


end KerRealKCIntLocalCauchy225
