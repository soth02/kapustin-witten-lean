import KerRealEvenSixCompactTestTransfer1226
import KerRealEvenSixBottomBound1161
import KerRealTraceEnergy776

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixPrimitiveTrace186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem primitive_compact_trace186 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hphi : PairSmooth (phi f)) :
    KerRealEvenSixCompactTestTransfer1226.CompactL2Zero (phi f) := by
  let E : (Fin 2 → ℝ) → ℝ := fun q =>
    ∫ t, KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) ![q 0,q 1,t]
      ∂KerRealStep5A5Completion754.rayMeasure
  have hEi : Integrable E := (KerRealTraceEnergy776.fibre_energy _ hE).2
  have hEn (q : Fin 2 → ℝ) : 0 ≤ E q :=
    integral_nonneg (fun _ => KWA3SliceEnergy.spatialDensity_nonneg _ _)
  have hb := KerRealEvenSixBottomBound1161.primitive_bound_ae f hf hE
  intro K hK
  have hc : Continuous (fun y : ℝ => 12*y^3*(∫ q, E q)) := by fun_prop
  have hu : Tendsto (fun y : ℝ => 12*y^3*(∫ q, E q))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    have hi : IntegrableOn (fun q : Fin 2 → ℝ => ‖phi f ![q 0,q 1,y]‖^2) K :=
      ContinuousOn.integrableOn_compact hK
        ((KerRealEvenSixCompactTestTransfer1226.slice_continuous _ hphi hy').norm.pow 2).continuousOn
    have hcomp : ∀ᵐ q : Fin 2 → ℝ,
        ‖phi f ![q 0,q 1,y]‖^2 ≤ 12*y^3*E q := by
      filter_upwards [hb] with q hq using hq y hy'
    calc
      (∫ q in K, ‖phi f ![q 0,q 1,y]‖^2) ≤ ∫ q in K, 12*y^3*E q :=
        setIntegral_mono_ae hi (hEi.integrableOn.const_mul _) hcomp
      _ = 12*y^3*(∫ q in K, E q) := integral_const_mul _ _
      _ ≤ 12*y^3*(∫ q, E q) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hEi (Eventually.of_forall hEn)) (by positivity)

end KerRealEvenSixPrimitiveTrace186
