import KerRealScaledRadialCumulative1062
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealRadialAverageScaleOrder1064

/-- Ordering needs no support or value-at-zero guard. All integrals below are
genuine compact-interval integrals, using the accepted smooth-profile supplier. -/
theorem scaled_radialA_antitone_scale_of_nonneg
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t)
    (c epsilon delta s : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) (hs : 0 < s) :
    KerRealRadialSolve1027.radialA
      (fun t : ℝ => (epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) s ≤
    KerRealRadialSolve1027.radialA
      (fun t : ℝ => (delta ^ 3)⁻¹ * b (t / delta ^ 2) / c) s := by
  have hd2 : 0 < delta ^ 2 := pow_pos hd 2
  have hsq : delta ^ 2 ≤ epsilon ^ 2 := by nlinarith
  have hleft : 0 ≤ s / epsilon ^ 2 := div_nonneg hs.le (sq_nonneg epsilon)
  have hends : s / epsilon ^ 2 ≤ s / delta ^ 2 :=
    div_le_div_of_nonneg_left hs.le hd2 hsq
  have hmass :
      (∫ v in (0 : ℝ)..(s / epsilon ^ 2), Real.sqrt v * b v) ≤
        ∫ v in (0 : ℝ)..(s / delta ^ 2), Real.sqrt v * b v := by
    apply intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hleft hends
    · apply (ae_restrict_iff' measurableSet_Ioc).mpr
      exact Filter.Eventually.of_forall (fun v hv =>
        mul_nonneg (Real.sqrt_nonneg v) (hn v hv.1.le))
    · exact KerRealScaledRadialCumulative1062.intervalIntegrable_sqrt_mul_profile b hb delta s
  have hdenom : 0 < 4 * c * s * Real.sqrt s := by positivity
  rw [KerRealScaledRadialCumulative1062.scaled_radialA_cumulative b hb c epsilon s hc he hs,
    KerRealScaledRadialCumulative1062.scaled_radialA_cumulative b hb c delta s hc hd hs]
  exact div_le_div_of_nonneg_right hmass hdenom.le

theorem scaled_radialA_antitone_scale
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta s : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) (hs : 0 < s) :
    KerRealRadialSolve1027.radialA
      (fun t : ℝ => (epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) s ≤
    KerRealRadialSolve1027.radialA
      (fun t : ℝ => (delta ^ 3)⁻¹ * b (t / delta ^ 2) / c) s := by
  exact scaled_radialA_antitone_scale_of_nonneg b hb hn c epsilon delta s hc he hd hde hs

end KerRealRadialAverageScaleOrder1064
