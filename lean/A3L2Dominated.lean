import A3SliceEnergy
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Dominated L2 limits on the actual half-space measure. The sequence,
majorant and pointwise convergence remain explicit inputs; no cutoff family
or graph membership is asserted by these functional-analytic consumers. -/
noncomputable section
namespace KWA3L2Dominated
open KWTargetPerturbation KWTargetEnergy MeasureTheory Filter
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E]

theorem dominated_memLp (F : Point → E) (G : Point → ℝ)
    (hF : AEStronglyMeasurable F halfSpaceMeasure) (hG : MemLp G 2 halfSpaceMeasure)
    (hb : ∀ᵐ p ∂halfSpaceMeasure, ‖F p‖ ≤ G p) : MemLp F 2 halfSpaceMeasure :=
  hG.mono' hF hb

theorem dominated_eLpNorm_zero (F : ℕ → Point → E) (G : Point → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) halfSpaceMeasure)
    (hG : MemLp G 2 halfSpaceMeasure)
    (hb : ∀ n, ∀ᵐ p ∂halfSpaceMeasure, ‖F n p‖ ≤ G p)
    (ht : ∀ᵐ p ∂halfSpaceMeasure, Tendsto (fun n => F n p) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 halfSpaceMeasure) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => ∫⁻ p, ‖F n p‖ₑ ^ (2 : ℝ) ∂halfSpaceMeasure)
      atTop (𝓝 0) := by
    have hm n : AEMeasurable (fun p => ‖F n p‖ₑ ^ (2 : ℝ)) halfSpaceMeasure :=
      (hF n).enorm.pow_const 2
    have hbound n : (fun p => ‖F n p‖ₑ ^ (2 : ℝ)) ≤ᵐ[halfSpaceMeasure]
        (fun p => ‖G p‖ₑ ^ (2 : ℝ)) := by
      filter_upwards [hb n] with p hp
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact ENNReal.coe_le_coe.mpr (show ‖F n p‖₊ ≤ ‖G p‖₊ from hp.trans (le_abs_self _))
    have hfin : (∫⁻ p, ‖G p‖ₑ ^ (2 : ℝ) ∂halfSpaceMeasure) ≠ ⊤ := by
      simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hG.2).ne
    have hlim : ∀ᵐ p ∂halfSpaceMeasure,
        Tendsto (fun n => ‖F n p‖ₑ ^ (2 : ℝ)) atTop (𝓝 (0 : ℝ≥0∞)) := by
      filter_upwards [ht] with p hp
      have hn := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
        (ENNReal.tendsto_coe.mpr hp.nnnorm)
      simpa using hn
    simpa using tendsto_lintegral_of_dominated_convergence'
      (fun p => ‖G p‖ₑ ^ (2 : ℝ)) hm hbound hfin hlim
  simp only [eLpNorm_eq_lintegral_rpow_enorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_ofNat]
  convert (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hi
    using 1
  simp

theorem dominated_toLp_zero (F : ℕ → Point → E) (G : Point → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) halfSpaceMeasure)
    (hG : MemLp G 2 halfSpaceMeasure)
    (hb : ∀ n, ∀ᵐ p ∂halfSpaceMeasure, ‖F n p‖ ≤ G p)
    (ht : ∀ᵐ p ∂halfSpaceMeasure, Tendsto (fun n => F n p) atTop (𝓝 0)) :
    Tendsto (fun n => (dominated_memLp (F n) G (hF n) hG (hb n)).toLp (F n))
      atTop (𝓝 (0 : Lp E 2 halfSpaceMeasure)) := by
  have hz : MemLp (0 : Point → E) 2 halfSpaceMeasure := MemLp.zero
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F
    (fun n => dominated_memLp (F n) G (hF n) hG (hb n)) 0 hz).mpr
      (by simpa only [sub_zero] using dominated_eLpNorm_zero F G hF hG hb ht)
  simpa only [MemLp.toLp_zero] using hh

variable [NormedSpace ℝ E]

theorem cutoff_memLp (c : Point → ℝ) (B : ℝ) (F : Point → E)
    (hc : AEStronglyMeasurable c halfSpaceMeasure) (hF : MemLp F 2 halfSpaceMeasure)
    (hb : ∀ᵐ p ∂halfSpaceMeasure, |c p| ≤ B) :
    MemLp (fun p => c p • F p) 2 halfSpaceMeasure := by
  have hG : MemLp (fun p => B * ‖F p‖) 2 halfSpaceMeasure := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hF.norm.const_smul B
  apply hG.mono' (hc.smul hF.1)
  filter_upwards [hb] with p hp
  simpa only [norm_smul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right hp (norm_nonneg (F p))

theorem cutoff_eLpNorm_error (c : ℕ → Point → ℝ) (B : ℝ) (F : Point → E)
    (hc : ∀ n, AEStronglyMeasurable (c n) halfSpaceMeasure)
    (hF : MemLp F 2 halfSpaceMeasure)
    (hb : ∀ n, ∀ᵐ p ∂halfSpaceMeasure, |c n p| ≤ B)
    (ht : ∀ᵐ p ∂halfSpaceMeasure, Tendsto (fun n => c n p) atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun p => c n p • F p - F p) 2 halfSpaceMeasure)
      atTop (𝓝 0) := by
  have hG : MemLp (fun p => (B+1) * ‖F p‖) 2 halfSpaceMeasure := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hF.norm.const_smul (B+1)
  apply dominated_eLpNorm_zero _ _ (fun n => ((hc n).smul hF.1).sub hF.1) hG
  · intro n
    filter_upwards [hb n] with p hp
    calc
      ‖c n p • F p - F p‖ ≤ ‖c n p • F p‖ + ‖F p‖ := norm_sub_le _ _
      _ ≤ B * ‖F p‖ + ‖F p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) _
      _ = (B+1) * ‖F p‖ := by ring
  · filter_upwards [ht] with p hp
    simpa only [one_smul, sub_self, Pi.sub_apply] using
      (hp.smul (tendsto_const_nhds (x := F p))).sub (tendsto_const_nhds (x := F p))

/-- Multiplication by the supplied bounded cutoffs converges in the actual
L2 space. The common bound is finite; no finite-measure premise is used. -/
theorem cutoff_toLp_tendsto (c : ℕ → Point → ℝ) (B : ℝ) (F : Point → E)
    (hc : ∀ n, AEStronglyMeasurable (c n) halfSpaceMeasure)
    (hF : MemLp F 2 halfSpaceMeasure)
    (hb : ∀ n, ∀ᵐ p ∂halfSpaceMeasure, |c n p| ≤ B)
    (ht : ∀ᵐ p ∂halfSpaceMeasure, Tendsto (fun n => c n p) atTop (𝓝 1)) :
    Tendsto (fun n => (cutoff_memLp (c n) B F (hc n) hF (hb n)).toLp
      (fun p => c n p • F p)) atTop (𝓝 (hF.toLp F)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => cutoff_memLp (c n) B F (hc n) hF (hb n)) F hF).mpr
  exact cutoff_eLpNorm_error c B F hc hF hb ht

end KWA3L2Dominated
