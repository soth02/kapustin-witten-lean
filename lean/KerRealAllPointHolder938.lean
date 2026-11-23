import KerRealTruncatedKernelMoments934
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open KerRealTruncatedKernelMoments934

namespace KerRealAllPointHolder938

theorem all_point_holder
    (h : Z → ℝ)
    (hmeas : AEStronglyMeasurable h (volume : Measure Z))
    (hnonneg : ∀ q : Z, 0 ≤ h q)
    (hfour : Integrable (fun q : Z => (h q)^4) (volume : Measure Z)) :
    ∀ z : Z,
      Integrable (fun q : Z => kernel (z-q) * h q) (volume : Measure Z) ∧
      (∫ q : Z, kernel (z-q) * h q) ≤
        (∫ t : Z, kernel t ^ (4/3 : ℝ)) ^ (3/4 : ℝ) *
          (∫ q : Z, |h q|^4) ^ (1/4 : ℝ) ∧
      (∫ t : Z, kernel t ^ (4/3 : ℝ)) ^ (3/4 : ℝ) *
          (∫ q : Z, |h q|^4) ^ (1/4 : ℝ) ≤
        fixedD * (∫ q : Z, |h q|^4) ^ (1/4 : ℝ) := by
  intro z
  have hk : ∀ q : Z, 0 ≤ kernel (z-q) := fun q => kernel_measurable_nonneg.2 _
  have hkm : AEStronglyMeasurable (fun q : Z => kernel (z-q))
      (volume : Measure Z) :=
    (kernel_measurable_nonneg.1.comp
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  have hpq : (4/3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmom := translated_moments (4/3 : ℝ) (Or.inr rfl)
  have hki := (hmom.2.2.2 z).1
  have hkn : ∀ q : Z, 0 ≤ kernel (z-q) ^ (4/3 : ℝ) :=
    fun q => Real.rpow_nonneg (hk q) _
  have hhn : ∀ q : Z, 0 ≤ (h q)^4 := fun q => pow_nonneg (hnonneg q) _
  let A : ℝ := ∫ t : Z, kernel t ^ (4/3 : ℝ)
  let B : ℝ := ∫ q : Z, (h q)^4
  have hA : 0 ≤ A := hmom.2.1
  have hB : 0 ≤ B := integral_nonneg hhn
  have ek : (∫⁻ q : Z, ENNReal.ofReal (kernel (z-q)) ^ (4/3 : ℝ)) =
      ENNReal.ofReal A := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hk _) (by norm_num : (0:ℝ) ≤ 4/3)]
    rw [← ofReal_integral_eq_lintegral_ofReal hki (Filter.Eventually.of_forall hkn),
      (hmom.2.2.2 z).2]
  have eh : (∫⁻ q : Z, ENNReal.ofReal (h q) ^ (4 : ℝ)) =
      ENNReal.ofReal B := by
    have he (q : Z) : ENNReal.ofReal (h q) ^ (4 : ℝ) =
        ENNReal.ofReal ((h q)^4) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (hnonneg q) (by norm_num : (0:ℝ) ≤ 4)]
      congr 1
      exact Real.rpow_natCast (h q) 4
    simp_rw [he]
    exact (ofReal_integral_eq_lintegral_ofReal hfour
      (Filter.Eventually.of_forall hhn)).symm
  have hprod : ∀ q : Z, 0 ≤ kernel (z-q) * h q :=
    fun q => mul_nonneg (hk q) (hnonneg q)
  have hmprod := hkm.mul hmeas
  have hbound : (∫⁻ q : Z, ENNReal.ofReal (kernel (z-q) * h q)) ≤
      ENNReal.ofReal (A ^ (3/4 : ℝ) * B ^ (1/4 : ℝ)) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Z) hpq
      hkm.aemeasurable.ennreal_ofReal hmeas.aemeasurable.ennreal_ofReal
    have ep : (1 / (4/3 : ℝ)) = 3/4 := by norm_num
    rw [ek, eh, ep] at hh
    simp only [Pi.mul_apply] at hh
    simp_rw [← ENNReal.ofReal_mul (hk _)] at hh
    rw [ENNReal.ofReal_rpow_of_nonneg hA (by norm_num : (0:ℝ) ≤ 3/4),
      ENNReal.ofReal_rpow_of_nonneg hB (by norm_num : (0:ℝ) ≤ 1/4),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)] at hh
    exact hh
  have hi : Integrable (fun q : Z => kernel (z-q) * h q)
      (volume : Measure Z) := by
    refine ⟨hmprod, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hprod)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  have hb : (∫ q : Z, kernel (z-q) * h q) ≤
      A ^ (3/4 : ℝ) * B ^ (1/4 : ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hprod)]
    exact hbound
  have habs : (∫ q : Z, |h q|^4) = B := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      change |h q|^4 = (h q)^4
      rw [abs_of_nonneg (hnonneg q)]
  refine ⟨hi, ?_, ?_⟩
  · rw [habs]
    exact hb
  · rw [habs]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB _)
    have hd := fixedD_pos_and_bound.2 z
    rw [(hmom.2.2.2 z).2] at hd
    exact hd

end KerRealAllPointHolder938
