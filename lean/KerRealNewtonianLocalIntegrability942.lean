import KerRealPuncturedKernel933
import KerRealTruncatedKernelMoments934
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace KerRealNewtonianLocalIntegrability942
open KerRealE1SymbolBridge924 KerRealPuncturedKernel933

/-- The accepted suppliers use definitionally identical scalar majorants. -/
theorem majorant_eq (t : Z) :
    truncatedMajorant t = KerRealTruncatedKernelMoments934.kernel t := rfl

/-- Specialize the accepted convergent moment, before using any real integral. -/
theorem truncated_integrable :
    Integrable KerRealTruncatedKernelMoments934.kernel (volume : Measure Z) := by
  simpa only [Real.rpow_one] using
    (KerRealTruncatedKernelMoments934.translated_moments 1 (Or.inl rfl)).1

theorem newtonian_measurable : Measurable newtonian := by
  change Measurable (fun t : Z =>
    (4 * Real.pi * KerRealTruncatedKernelMoments934.radius t)⁻¹)
  exact (measurable_const.mul
    KerRealTruncatedKernelMoments934.continuous_radius.measurable).inv

theorem newtonian_eq_c0_div (t : Z) : newtonian t = c0 / radius t := by
  simp only [newtonian, c0, mul_inv_rev, div_eq_mul_inv]
  ring

theorem newtonian_nonneg (t : Z) : 0 ≤ newtonian t := by
  rw [newtonian_eq_c0_div]
  exact div_nonneg c0_pos.le (Real.sqrt_nonneg _)

/-- Global comparison, including radius zero and the strict truncation face r=2. -/
theorem newtonian_abs_le_majorant_add_c0 (t : Z) :
    |newtonian t| ≤ KerRealTruncatedKernelMoments934.kernel t + c0 := by
  have hk := KerRealTruncatedKernelMoments934.kernel_measurable_nonneg.2 t
  rw [abs_of_nonneg (newtonian_nonneg t), newtonian_eq_c0_div]
  have hrn : 0 ≤ radius t := Real.sqrt_nonneg _
  by_cases hz : radius t = 0
  · simp only [hz, div_zero]
    exact add_nonneg hk c0_pos.le
  have hrp : 0 < radius t := lt_of_le_of_ne hrn (Ne.symm hz)
  by_cases hr1 : radius t < 1
  · have hkval : KerRealTruncatedKernelMoments934.kernel t = c0 / (radius t)^2 := by
      change (if 0 < radius t ∧ radius t < 2 then c0 / (radius t)^2 else 0) = _
      rw [if_pos ⟨hrp, by linarith⟩]
    have hsmall : c0 / radius t ≤ c0 / (radius t)^2 := by
      apply (div_le_div_iff₀ hrp (sq_pos_of_pos hrp)).2
      exact mul_le_mul_of_nonneg_left (by nlinarith : (radius t)^2 ≤ radius t) c0_pos.le
    rw [hkval]
    exact hsmall.trans (le_add_of_nonneg_right c0_pos.le)
  · have hlarge : c0 / radius t ≤ c0 := by
      apply (div_le_iff₀ hrp).2
      have : 1 ≤ radius t := le_of_not_gt hr1
      nlinarith [c0_pos]
    exact hlarge.trans (le_add_of_nonneg_left hk)

/-- Accepted940 L0N, with the literal933 Newtonian kernel and ambient volume. -/
theorem newtonian_integrableOn_compact
    (K : Set KerRealE1SymbolBridge924.Z) (hK : IsCompact K) :
    IntegrableOn KerRealPuncturedKernel933.newtonian K
      (volume : Measure KerRealE1SymbolBridge924.Z) := by
  have hc : IntegrableOn (fun _ : Z => c0) K (volume : Measure Z) :=
    integrableOn_const.mpr (Or.inr hK.measure_lt_top)
  have hg : IntegrableOn
      (fun t : Z => KerRealTruncatedKernelMoments934.kernel t + c0) K
      (volume : Measure Z) := truncated_integrable.integrableOn.add hc
  apply hg.mono' newtonian_measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs] using newtonian_abs_le_majorant_add_c0 t

end KerRealNewtonianLocalIntegrability942
