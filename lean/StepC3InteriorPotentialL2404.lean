import PintCap
import PintSplit
import PintPrincipal
import PintHardy

set_option autoImplicit false
open MeasureTheory Set

namespace StepC3InteriorPotentialL2404

open KWAlignedAugmentedSource KWA3StaticSlices KWA3OutputL2 KWA3TransverseSymmetry in
/-- The actual potential vanishes at the zero value (re-proved inline; not the 341 lemma). -/
theorem potential_zero_inline (d : KWTargetApproximation.Data) (z : KWA3StaticSlices.SpatialPoint) :
    KWA3TransverseSymmetry.potential d z 0 = 0 := by
  have hz := KWCapBound333.fibre_smul
    ((staticSliceBackground d).1 z)
    ((staticSliceBackground d).2 z) 0
    (0 : KWAlignedAugmentedSource.Value)
  simpa only [zero_smul, KWCapArrow338.potential_eq_fibre] using hz

theorem pack_zero_inline : KWA3OutputL2.pack (0 : KWAlignedAugmentedSource.Value) = 0 := by
  have h := KWPintSplit.pack_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem lower_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (R h : Real)
    (hR : 0 ≤ R) (hh : 0 < h) :
    ∃ B : Real, 0 ≤ B ∧
      ∀ (v : KWA3StaticSlices.SliceCorrection)
        (hv : KWA3SliceCore.SliceCore v)
        (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2
          KWA3SliceMeasure.spatialMeasure),
        tsupport (KWA3SliceCore.sliceValue v) ⊆
          KWEnergyStepC3S12Seam287.OmegaSet R h →
        ∃ hp : MeasureTheory.MemLp
          (fun z => KWA3OutputL2.pack (KWA3TransverseSymmetry.potential d z
            (KWA3TransverseSymmetry.fieldValue (v.1 z) (v.2 z))))
          2 KWA3SliceMeasure.spatialMeasure,
          ‖hp.toLp (fun z => KWA3OutputL2.pack (KWA3TransverseSymmetry.potential d z
            (KWA3TransverseSymmetry.fieldValue (v.1 z) (v.2 z))))‖ ≤
            B * Real.sqrt
              (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure) := by
  -- Step 1: the constant is chosen before every field.
  obtain ⟨B, hB0, hB⟩ := KWCapBasisConsumer341.cap_potential_bound d hs R h hR hh
    (KWPintCap.cap_isCompact R h)
  refine ⟨B, hB0, ?_⟩
  intro v hv hm hsupp
  set F : KWA3StaticSlices.SpatialPoint → KWA3OutputL2.OutputValue :=
    fun z => KWA3OutputL2.pack (KWA3TransverseSymmetry.potential d z
      (KWA3TransverseSymmetry.fieldValue (v.1 z) (v.2 z))) with hFdef
  -- Step 2: pointwise bound everywhere.
  have hpt : ∀ z, ‖F z‖ ≤
      B * ‖KWA3OutputL2.pack (KWA3TransverseSymmetry.fieldValue (v.1 z) (v.2 z))‖ := by
    intro z
    by_cases hz : z ∈ tsupport (KWA3SliceCore.sliceValue v)
    · exact hB z (KWPintCap.omega_subset_cap R h (hsupp hz)) _
    · simp only [hFdef]
      rw [KWPintSplit.value_zero_off_support v z hz, potential_zero_inline, pack_zero_inline,
        norm_zero, mul_zero]
  -- Step 3: MemLp F from the exact split F = Hpt - Pv.
  have hFeq : KWE3HExt146.Hpt d v - KWPintPrincipal.Pv v = F := by
    funext z
    rw [Pi.sub_apply, KWPintSplit.hpt_split]
    simp only [KWPintPrincipal.Pv, hFdef, add_sub_cancel_right]
  have hp : MeasureTheory.MemLp F 2 KWA3SliceMeasure.spatialMeasure :=
    hFeq ▸ hm.sub (KWPintPrincipal.principal_memLp v hv)
  refine ⟨hp, ?_⟩
  -- Step 4: integrate the squared pointwise bound.
  have hint : Integrable (fun z => ‖F z‖ ^ 2) KWA3SliceMeasure.spatialMeasure :=
    (memLp_two_iff_integrable_sq_norm hp.1).1 hp
  have hvd := KWPintHardy.valueDensity_integrable v hv
  have hsq : ∀ z, ‖F z‖ ^ 2 ≤ B ^ 2 * KWLeafO112.valueDensity v z := by
    intro z
    rw [← KWPintSplit.value_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt z) 2
  have hI0 : 0 ≤ ∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure := by
    apply integral_nonneg
    intro z
    rw [← KWPintSplit.value_norm_sq]
    positivity
  have hle : ∫ z, ‖F z‖ ^ 2 ∂KWA3SliceMeasure.spatialMeasure ≤
      B ^ 2 * ∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure := by
    rw [← integral_const_mul]
    exact integral_mono hint (hvd.const_mul _) hsq
  -- Step 5: the L2 norm squared is the integral of the pointwise squared norm.
  have hnorm : ‖hp.toLp F‖ ^ 2 = ∫ z, ‖F z‖ ^ 2 ∂KWA3SliceMeasure.spatialMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with z hz
    rw [hz, real_inner_self_eq_norm_sq]
  have hs0 := Real.sqrt_nonneg
    (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure)
  have hss := Real.sq_sqrt hI0
  have hfin : ‖hp.toLp F‖ ^ 2 ≤
      (B * Real.sqrt (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure)) ^ 2 := by
    rw [mul_pow, hss, hnorm]
    exact hle
  have hb0 := mul_nonneg hB0 hs0
  have hn0 := norm_nonneg (hp.toLp F)
  nlinarith

end StepC3InteriorPotentialL2404
