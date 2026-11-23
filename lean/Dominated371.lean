import LeibSmul359
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace KWExh371
open KWSzaHtail258 KWSeamm280

/-- An independent L2 envelope and ae pointwise limit imply the carrier limit. -/
theorem dominated_L2 (a : ℕ → Carrier muX) (u : Carrier muX)
    (B : X3 → ℝ) (hB : MemLp B (2 : ℝ≥0∞) muX)
    (hbound : ∀ n, ∀ᵐ x ∂muX, ‖a n x - u x‖ ≤ B x)
    (hlim : ∀ᵐ x ∂muX, Tendsto (fun n => a n x - u x) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 u) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' a u).mpr
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hpow : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hi : Tendsto
      (fun n => ∫⁻ x, ‖a n x - u x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂muX)
      atTop (𝓝 0) := by
    have hd := tendsto_lintegral_of_dominated_convergence'
      (μ := muX) (f := fun _ : X3 => (0 : ℝ≥0∞))
      (fun x => ‖B x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun n => ((Lp.memLp (a n)).1.sub (Lp.memLp u).1).enorm.pow_const _)
      (fun n => (hbound n).mono fun x hx => ENNReal.rpow_le_rpow
        (by
          rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self (B x))))
        ENNReal.toReal_nonneg)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hB.2).ne
      (hlim.mono fun x hx => by
        have hn : Tendsto (fun n => ‖a n x - u x‖ₑ) atTop (𝓝 0) := by
          simpa only [norm_zero, ENNReal.ofReal_zero, ofReal_norm_eq_enorm]
            using ENNReal.tendsto_ofReal hx.norm
        simpa only [ENNReal.zero_rpow_of_pos hpow] using
          hn.ennrpow_const (2 : ℝ≥0∞).toReal)
    simpa only [lintegral_zero] using hd
  simp only [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt]
  simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpow)] using
    hi.ennrpow_const (1 / (2 : ℝ≥0∞).toReal)

end KWExh371
