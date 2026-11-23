import Null893
import Height893
import EnergyAlgebra893
import Integrability893
set_option autoImplicit false
noncomputable section
namespace KerRealTypeICompactGreenCompletion893
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open KerRealCovariantSquareCompletion882
open scoped ContDiff ENNReal Topology RealInnerProductSpace

theorem typeI_compact_green796
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode f) z = 0)
    (eta : SpatialPoint → ℝ) (heta : ContDiff ℝ (∞ : WithTop ℕ∞) eta)
    (hc : HasCompactSupport eta) (hh : tsupport eta ⊆ spatialH) :
    (∫ z, (eta z)^2 * verticalDensityI f z ∂spatialMeasure) ≤
      4 * ∫ z, cutoffError eta f z ∂spatialMeasure := by
  let E : SpatialPoint → ℝ := fun z => ∑ j : Fin 3, ‖covD d j (proj 0 f) z‖^2
  let M : SpatialPoint → ℝ := fun z => ∑ i : Fin 3, ‖phiAct d i (proj 0 f) z‖^2
  let C : SpatialPoint → ℝ := fun z => eta z * ∑ j : Fin 3,
    spatialCoordDeriv eta z j * inner (proj 0 f z) (covD d j (proj 0 f) z)
  have hnull := kernel_nested_zero d hs f hker
  have hcur := KerRealCompactCurrentIntegral890.typeI_compact_current_identity
    d hs f hf eta heta hc hh
  have heq : (fun z => (eta z)^2 *
      ((E z + M z) - inner (projValue 0 (f z))
        (projValue 0 (literalH d (literalH d f) z)))) =ᵐ[spatialMeasure]
      (fun z => (eta z)^2 * (E z + M z)) := by
    filter_upwards [ae_restrict_mem KerRealNestedOperatorCompletion880.spatialH_open.measurableSet]
      with z hz
    simp [hnull z hz, projValue]
  have htotal : Integrable (fun z => (eta z)^2 * (E z + M z)) spatialMeasure :=
    hcur.1.congr heq
  have hidentity : (∫ z, (eta z)^2 * (E z + M z) ∂spatialMeasure) =
      -2 * ∫ z, C z ∂spatialMeasure := by
    rw [← integral_congr_ae heq]
    exact hcur.2.2
  have hE : Integrable (fun z => (eta z)^2 * E z) spatialMeasure :=
    cov_energy_integrable d hs f hf eta heta hc hh
  have hM : Integrable (fun z => (eta z)^2 * M z) spatialMeasure := by
    convert htotal.sub hE using 1
    funext z
    change (eta z)^2 * M z = (eta z)^2 * (E z + M z) - (eta z)^2 * E z
    ring
  have hB := cutoff_error_integrable f hf eta heta hc hh
  have hV : Integrable (fun z => (eta z)^2 * verticalDensityI f z) spatialMeasure := by
    simp_rw [height_energy d]
    apply weighted_integrable eta _ heta _ hc hh
    have hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) (covD d 2 (proj 0 f)) spatialH :=
      (contDiffOn_piLp (2 : ENNReal)).mpr
        (KerRealLocalGreenCurrent888.covD_component_smooth d hs (proj 0 f)
          (KerRealLocalGreenCurrent888.proj0_smooth f hf) 2)
    exact hg.norm_sq ℝ
  have hmass : 0 ≤ ∫ z, (eta z)^2 * M z ∂spatialMeasure := by
    apply integral_nonneg
    intro z
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hsplit : (∫ z, (eta z)^2 * (E z + M z) ∂spatialMeasure) =
      (∫ z, (eta z)^2 * E z ∂spatialMeasure) +
        (∫ z, (eta z)^2 * M z ∂spatialMeasure) := by
    simp_rw [mul_add]
    exact integral_add hE hM
  have hY := integral_mono (hcur.2.1.const_mul (-2))
    ((hE.div_const 2).add (hB.const_mul 2)) (fun z => young_current d f eta z)
  have hY' : -2 * (∫ z, C z ∂spatialMeasure) ≤
      (∫ z, (eta z)^2 * E z ∂spatialMeasure) / 2 +
        2 * ∫ z, cutoffError eta f z ∂spatialMeasure := by
    simpa only [Pi.add_apply, integral_const_mul, integral_add (hE.div_const 2) (hB.const_mul 2),
      integral_div, E, C] using hY
  have hA : (∫ z, (eta z)^2 * E z ∂spatialMeasure) ≤
      4 * ∫ z, cutoffError eta f z ∂spatialMeasure := by
    apply absorption _ _ _ hmass
    rw [← hsplit, hidentity]
    exact hY'
  exact le_trans (integral_mono hV hE (fun z =>
    mul_le_mul_of_nonneg_left (vertical_le_energy d f z) (sq_nonneg _))) hA

end KerRealTypeICompactGreenCompletion893
