import KerRealLocalGreenCurrent888
import CoordinateCurrent890
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KerRealCovariantSquareCompletion882 MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
namespace KerRealCompactCurrentIntegral890

theorem current_smooth
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => (inner (proj 0 f z) (covD d j (proj 0 f) z) : ℝ)) spatialH := by
  have hg := KerRealLocalGreenCurrent888.proj0_smooth f hf
  have hd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (covD d j (proj 0 f)) spatialH :=
    (contDiffOn_piLp (2 : ENNReal)).mpr
      (KerRealLocalGreenCurrent888.covD_component_smooth d hs (proj 0 f) hg j)
  exact hg.inner ℝ hd

theorem typeI_compact_current_identity
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (eta : SpatialPoint → ℝ) (heta : ContDiff ℝ (∞ : WithTop ℕ∞) eta)
    (hc : HasCompactSupport eta) (hh : tsupport eta ⊆ spatialH) :
    Integrable (fun z => (eta z)^2 *
      ((∑ j : Fin 3, ‖covD d j (proj 0 f) z‖^2) +
       (∑ i : Fin 3, ‖phiAct d i (proj 0 f) z‖^2) -
       inner (projValue 0 (f z)) (projValue 0 (literalH d (literalH d f) z)))) spatialMeasure ∧
    Integrable (fun z => eta z * ∑ j : Fin 3,
      spatialCoordDeriv eta z j * inner (proj 0 f z) (covD d j (proj 0 f) z)) spatialMeasure ∧
    (∫ z, (eta z)^2 *
      ((∑ j : Fin 3, ‖covD d j (proj 0 f) z‖^2) +
       (∑ i : Fin 3, ‖phiAct d i (proj 0 f) z‖^2) -
       inner (projValue 0 (f z)) (projValue 0 (literalH d (literalH d f) z))) ∂spatialMeasure) =
      -2 * ∫ z, eta z * ∑ j : Fin 3,
        spatialCoordDeriv eta z j * inner (proj 0 f z) (covD d j (proj 0 f) z) ∂spatialMeasure := by
  let J : Fin 3 → SpatialPoint → ℝ := fun j z =>
    inner (proj 0 f z) (covD d j (proj 0 f) z)
  have hj (j : Fin 3) := CompactCurrentCalculus890.coordinate_current_identity eta (J j)
    heta (current_smooth d hs f hf j) hc hh j
  have hA : Integrable (fun z => ∑ j : Fin 3, (eta z)^2 * spatialCoordDeriv (J j) z j)
      spatialMeasure := integrable_finset_sum _ (fun j _ => (hj j).1)
  have hB : Integrable (fun z => ∑ j : Fin 3,
      eta z * spatialCoordDeriv eta z j * J j z) spatialMeasure :=
    integrable_finset_sum _ (fun j _ => (hj j).2.1)
  have hlocal : ∀ᵐ z ∂spatialMeasure,
      (∑ j : Fin 3, (eta z)^2 * spatialCoordDeriv (J j) z j) = (eta z)^2 *
      ((∑ j : Fin 3, ‖covD d j (proj 0 f) z‖^2) +
       (∑ i : Fin 3, ‖phiAct d i (proj 0 f) z‖^2) -
       inner (projValue 0 (f z)) (projValue 0 (literalH d (literalH d f) z))) := by
    filter_upwards [ae_restrict_mem KerRealNestedOperatorCompletion880.spatialH_open.measurableSet]
      with z hz
    rw [← Finset.mul_sum]
    exact congrArg ((eta z)^2 * ·)
      (KerRealLocalGreenCurrent888.typeI_local_green_current d hs f hf z hz)
  have hcross (z : SpatialPoint) :
      (∑ j : Fin 3, eta z * spatialCoordDeriv eta z j * J j z) =
      eta z * ∑ j : Fin 3, spatialCoordDeriv eta z j * J j z := by
    simp only [Finset.mul_sum, mul_assoc]
  refine ⟨hA.congr hlocal, ?_, ?_⟩
  · exact hB.congr (Filter.Eventually.of_forall hcross)
  · rw [← integral_congr_ae hlocal]
    change (∫ z, ∑ j : Fin 3, (eta z)^2 * spatialCoordDeriv (J j) z j ∂spatialMeasure) =
      -2 * ∫ z, eta z * ∑ j : Fin 3, spatialCoordDeriv eta z j * J j z ∂spatialMeasure
    simp_rw [← hcross]
    rw [integral_finset_sum _ (fun j _ => (hj j).1),
      integral_finset_sum _ (fun j _ => (hj j).2.1)]
    simp_rw [(hj _).2.2]
    rw [Finset.mul_sum]

end KerRealCompactCurrentIntegral890
