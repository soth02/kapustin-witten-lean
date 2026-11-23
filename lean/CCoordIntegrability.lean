import CCoord0Box
import CSliceWeakDerivative

noncomputable section
set_option maxHeartbeats 1000000
namespace KWCCoordIntegrability
open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices KWCCoordAverage KWCBoxFubini KWCCoord0Box
open scoped ContDiff ENNReal Topology

theorem continuous_coordAverage {f : SpatialPoint → ℝ} (hf : Continuous f)
    (a b : SpatialPoint) : Continuous (coordAverage f a b) := by
  have hj : Continuous (fun p : SpatialPoint × ℝ => f (update p.1 0 p.2)) := by
    exact hf.comp (continuous_update 0)
  have hc := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (z : SpatialPoint) (t : ℝ) => f (update z 0 t)) hj
    (isCompact_Icc (a := a 0) (b := b 0))
  have heq : (fun z => ∫ t in Ico (a 0) (b 0), f (update z 0 t)) =
      (fun z => ∫ t in Icc (a 0) (b 0), f (update z 0 t)) := by
    funext z
    exact setIntegral_congr_set Ico_ae_eq_Icc
  have hi : Continuous (fun z => ∫ t in Ico (a 0) (b 0), f (update z 0 t)) := by
    rw [heq]
    exact hc
  exact continuous_const.mul hi

theorem box_integrable_of_continuous {g : SpatialPoint → ℝ} (hg : Continuous g)
    (a b : SpatialPoint) : Integrable g (Measure.pi (edgeMeasure a b)) := by
  rw [← volume_restrict_box]
  exact integrableOn_box_of_continuous hg a b

theorem deviation_integrable {f : SpatialPoint → ℝ} (hf : Continuous f)
    (a b : SpatialPoint) :
    Integrable (fun z => (f z - coordAverage f a b z)^2) (Measure.pi (edgeMeasure a b)) :=
  box_integrable_of_continuous ((hf.sub (continuous_coordAverage hf a b)).pow 2) a b

theorem derivative_integrable {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (a b : SpatialPoint) :
    Integrable (fun z => (spatialCoordDeriv f z 0)^2) (Measure.pi (edgeMeasure a b)) := by
  exact box_integrable_of_continuous ((KWCSliceWeakDerivative.D3_continuous f hf 0).pow 2) a b

theorem iterated_integrable {g : SpatialPoint → ℝ} (a b : SpatialPoint)
    (hg : Integrable g (Measure.pi (edgeMeasure a b))) :
    Integrable (fun y => ∫ t, g (insert0 t y) ∂edgeMeasure a b 0) (restMeasure a b) := by
  have hmp : MeasurePreserving (peel : SpatialPoint → ℝ × (Fin 2 → ℝ))
      (Measure.pi (edgeMeasure a b)) ((edgeMeasure a b 0).prod (restMeasure a b)) := by
    simpa [peel, restMeasure] using measurePreserving_piFinSuccAbove (edgeMeasure a b) (0 : Fin 3)
  have hi : Integrable (fun p => g (peel.symm p))
      ((edgeMeasure a b 0).prod (restMeasure a b)) :=
    (hmp.integrable_comp_emb peel.measurableEmbedding).mp (by
      have heq : ((fun p => g (peel.symm p)) ∘ (peel : SpatialPoint → ℝ × (Fin 2 → ℝ))) = g := by
        funext z
        exact congrArg g (peel.symm_apply_apply z)
      rw [heq]
      exact hg)
  exact hi.integral_prod_right

/-- The originally dispatched estimate, with no supplied integrability assumptions. -/
theorem coord0_box_estimate_smooth {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (a b : SpatialPoint) (hab : ∀ j, a j < b j) :
    (∫ z in box a b, (f z - coordAverage f a b z)^2) ≤
      (b 0 - a 0)^2 * ∫ z in box a b, (spatialCoordDeriv f z 0)^2 := by
  exact coord0_box_estimate hf a b hab (deviation_integrable hf.continuous a b)
    (derivative_integrable hf a b)
    ((iterated_integrable a b (derivative_integrable hf a b)).const_mul _)
end KWCCoordIntegrability
