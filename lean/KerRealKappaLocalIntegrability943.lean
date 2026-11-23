import KerRealPuncturedKernel933
import KerRealTruncatedKernelMoments934
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace KerRealKappaLocalIntegrability943
open KerRealE1SymbolBridge924
open KerRealPuncturedKernel933

theorem radius_eq934 (t : Z) :
    radius t = KerRealTruncatedKernelMoments934.radius t := rfl

theorem kappa_measurable (j : Fin 3) : Measurable (fun t : Z => kappa t j) := by
  exact (measurable_pi_apply j).div
    (measurable_const.mul (KerRealTruncatedKernelMoments934.continuous_radius.measurable.pow_const 3))

theorem truncated_integrable :
    Integrable KerRealTruncatedKernelMoments934.kernel (volume : Measure Z) := by
  simpa only [Real.rpow_one] using
    (KerRealTruncatedKernelMoments934.translated_moments 1 (Or.inl rfl)).1

theorem kappa_abs_le_radial (t : Z) (ht : t ≠ 0) (j : Fin 3) :
    |kappa t j| ≤ c0 / radius t ^ 2 := by
  have hr := radius_pos t ht
  have hc := c0_pos
  have hj : |t j| ≤ radius t := KerRealTruncatedKernelMoments934.coord_abs_le_radius t j
  have he : |kappa t j| = (c0 / radius t ^ 3) * |t j| := by
    rw [kappa, abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos),
      abs_of_pos (pow_pos hr 3)]
    unfold c0
    field_simp
  rw [he]
  calc
    _ ≤ (c0 / radius t ^ 3) * radius t :=
      mul_le_mul_of_nonneg_left hj (div_nonneg hc.le (pow_nonneg hr.le 3))
    _ = c0 / radius t ^ 2 := by field_simp; ring

theorem kappa_abs_le_majorant (t : Z) (j : Fin 3) :
    |kappa t j| ≤ KerRealTruncatedKernelMoments934.kernel t + c0 := by
  have hc := c0_pos
  have hk := KerRealTruncatedKernelMoments934.kernel_measurable_nonneg.2 t
  by_cases ht : t = 0
  · subst t
    simpa only [kappa, Pi.zero_apply, zero_div, abs_zero] using add_nonneg hk hc.le
  have hr := radius_pos t ht
  have hb := kappa_abs_le_radial t ht j
  by_cases hs : radius t < 1
  · have he : KerRealTruncatedKernelMoments934.kernel t = c0 / radius t ^ 2 := by
      rw [KerRealTruncatedKernelMoments934.kernel, if_pos ⟨hr, hs.trans (by norm_num)⟩]
      rfl
    rw [he]
    exact hb.trans (le_add_of_nonneg_right hc.le)
  · have hsq : 1 ≤ radius t ^ 2 := by nlinarith [le_of_not_gt hs]
    have hd : c0 / radius t ^ 2 ≤ c0 :=
      (div_le_iff₀ (pow_pos hr 2)).2 (by nlinarith)
    exact (hb.trans hd).trans (le_add_of_nonneg_left hk)

theorem kappa_integrableOn_compact
    (K : Set KerRealE1SymbolBridge924.Z) (hK : IsCompact K) (j : Fin 3) :
    IntegrableOn (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.kappa q j)
      K (volume : Measure KerRealE1SymbolBridge924.Z) := by
  have hi : IntegrableOn (fun t : Z => KerRealTruncatedKernelMoments934.kernel t + c0)
      K (volume : Measure Z) :=
    truncated_integrable.integrableOn.add (integrableOn_const.mpr (Or.inr hK.measure_lt_top))
  exact hi.mono' (kappa_measurable j).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using kappa_abs_le_majorant t j))

end KerRealKappaLocalIntegrability943
