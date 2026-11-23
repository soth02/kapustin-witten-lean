import PintCap
import PintSplit
import PintPrincipal
import PintHardy
import S11Star245
import Seam287

set_option autoImplicit false

open MeasureTheory Set

namespace StepC3InteriorAssembly411

theorem p_int_of_potential_bound (d : KWTargetApproximation.Data) (R : Real) (hR : 0 ≤ R)
    (hpot : ∀ h : Real, 0 < h → ∃ B : Real, 0 ≤ B ∧
      ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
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
              (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure)) :
    KWEnergyStepC3S12Seam287.P_int d R hR := by
  -- Step 1: the constant `1 + B + 2/h` is fixed before every field.
  intro h hh
  obtain ⟨B, hB0, hB⟩ := hpot h hh
  have h2h : 0 ≤ 2 / h := div_nonneg zero_le_two hh.le
  refine ⟨1 + B + 2 / h, by linarith, ?_⟩
  intro v hv hm hsupp
  have hsO : tsupport (KWA3SliceCore.sliceValue v) ⊆ KWEnergyStepC3S12Seam287.OmegaSet R h :=
    hsupp.trans inter_subset_left
  have hsB : tsupport (KWA3SliceCore.sliceValue v) ⊆ KWEnergyStepC3S11Lean245.rBall (7 * R / 4) :=
    hsupp.trans inter_subset_right
  -- Step 2: the potential bound at the same `hm`.
  obtain ⟨hp, hpB⟩ := hB v hv hm hsO
  -- Step 3: `Hpt - potential = Pv` pointwise, hence as L² classes.
  have hpt : ∀ z, KWE3HExt146.Hpt d v z -
      KWA3OutputL2.pack (KWA3TransverseSymmetry.potential d z
        (KWA3TransverseSymmetry.fieldValue (v.1 z) (v.2 z))) = KWPintPrincipal.Pv v z := by
    intro z
    rw [KWPintSplit.hpt_split, add_sub_cancel_left]
    rfl
  have hGle : ‖(KWPintPrincipal.principal_memLp v hv).toLp (KWPintPrincipal.Pv v)‖ ≤
      ‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
        B * Real.sqrt (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure) := by
    have heq : (KWPintPrincipal.principal_memLp v hv).toLp (KWPintPrincipal.Pv v) =
        hm.toLp (KWE3HExt146.Hpt d v) - hp.toLp _ := by
      rw [← MemLp.toLp_sub hm hp]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z => (hpt z).symm)
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hpB)
  -- Step 4: E3 density = principal gradient + Hardy slots, integrated.
  have hht : tsupport (KWA3SliceCore.sliceValue v) ⊆ {z | h / 2 < z 2} :=
    fun z hz => KWPintCap.omega_height R h z (hsO hz)
  obtain ⟨hHi, hHb⟩ := KWPintHardy.hardy_bound v hv h hh hht
  have hGi := KWPintPrincipal.gradient_integrable v hv
  have hint : ∫ z, KWA3SliceEnergy.spatialDensity v z ∂KWA3SliceMeasure.spatialMeasure =
      (∫ z, KWPintPrincipal.Gv v z ∂KWA3SliceMeasure.spatialMeasure) +
        ∫ z, KWPintHardy.Hv v z ∂KWA3SliceMeasure.spatialMeasure := by
    rw [← integral_add hGi hHi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    rw [KWPintHardy.density_split]
    rfl
  have hGn : 0 ≤ ∫ z, KWPintPrincipal.Gv v z ∂KWA3SliceMeasure.spatialMeasure :=
    integral_nonneg fun z => by unfold KWPintPrincipal.Gv; positivity
  have hHn : 0 ≤ ∫ z, KWPintHardy.Hv v z ∂KWA3SliceMeasure.spatialMeasure :=
    integral_nonneg fun z => KWPintHardy.Hv_nonneg v z
  have hsqrt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt a + Real.sqrt b :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  -- Step 5: Hardy at height `h/2`.
  have hT : Real.sqrt (∫ z, KWPintHardy.Hv v z ∂KWA3SliceMeasure.spatialMeasure) ≤
      2 / h * Real.sqrt (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure) := by
    calc _ ≤ Real.sqrt ((2 / h) ^ 2 *
          ∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure) :=
          Real.sqrt_le_sqrt hHb
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2h]
  have hE : ‖KWE3JetCarrier121.coreElement v hv‖ ≤
      ‖(KWPintPrincipal.principal_memLp v hv).toLp (KWPintPrincipal.Pv v)‖ +
        2 / h * Real.sqrt (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure) := by
    rw [KWEnergyStepC3S11Lean245.link_E3 v hv, KWPintPrincipal.principal_norm v hv, hint]
    exact (hsqrt _ _ hGn hHn).trans (add_le_add le_rfl hT)
  -- Step 6: identify `M` with the restricted compact term and combine.
  rw [← KWEnergyStepC3S11Lean245.link_vD R hR v hv hsB]
  have hNn := norm_nonneg (hm.toLp (KWE3HExt146.Hpt d v))
  have hMn := Real.sqrt_nonneg (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure)
  nlinarith [mul_nonneg hB0 hNn, mul_nonneg h2h hNn]

end StepC3InteriorAssembly411
