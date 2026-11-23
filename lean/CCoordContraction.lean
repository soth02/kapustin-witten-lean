import CCoordIntegrability

noncomputable section
set_option maxHeartbeats 1000000
namespace KWCCoordContraction
open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices KWCCoordAverage KWCBoxFubini KWCCoord0Box KWCCoordIntegrability
open scoped ContDiff ENNReal Topology

theorem normalized_edge_square (g : ℝ → ℝ) (hg : Continuous g) {a b : ℝ} (hab : a < b) :
    (∫ t in Ico a b, ((b-a)⁻¹ * ∫ s in Ico a b, g s)^2) ≤ ∫ t in Ico a b, (g t)^2 := by
  have hL : 0 < b-a := sub_pos.mpr hab
  have hcs := KWCIntervalPoincare.sq_integral_le g hg hab
  rw [← KWCIntervalPoincare.restrict_Ico_Ioc a b] at hcs
  calc (∫ t in Ico a b, ((b-a)⁻¹ * ∫ s in Ico a b, g s)^2)
      = (b-a) * ((b-a)⁻¹ * ∫ s in Ico a b, g s)^2 := by
        rw [setIntegral_const]
        simp only [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
    _ = (∫ s in Ico a b, g s)^2 / (b-a) := by field_simp; ring
    _ ≤ ∫ t in Ico a b, (g t)^2 := (div_le_iff₀ hL).mpr (by nlinarith [hcs])

theorem contraction_section {f : SpatialPoint → ℝ} (hf : Continuous f)
    (a b : SpatialPoint) (h0 : a 0 < b 0) (y : Fin 2 → ℝ) :
    (∫ t, (coordAverage f a b (insert0 t y))^2 ∂edgeMeasure a b 0) ≤
      ∫ t, (f (insert0 t y))^2 ∂edgeMeasure a b 0 := by
  have hg : Continuous (fun t => f (insert0 t y)) := by
    have he : (fun t => insert0 t y) = (fun t => update (insert0 (a 0) y) 0 t) := by
      funext t; exact (update_insert0 t (a 0) y).symm
    have hi : Continuous (fun t => insert0 t y) := by
      rw [he]
      exact continuous_const.update (0 : Fin 3) continuous_id
    exact hf.comp hi
  have h := normalized_edge_square (fun t => f (insert0 t y)) hg h0
  have he : ∀ t, coordAverage f a b (insert0 t y) =
      (b 0-a 0)⁻¹ * ∫ s in Ico (a 0) (b 0), f (insert0 s y) := by
    intro t
    unfold coordAverage
    simp only [update_insert0]
  simpa only [edgeMeasure, he] using h

/-- Averaging contracts the squared integral for continuous fields. In particular
this theorem can be used again on continuous coordinate averages. -/
theorem coord0_contraction {f : SpatialPoint → ℝ} (hf : Continuous f)
    (a b : SpatialPoint) (hab : ∀ j, a j < b j) :
    (∫ z in box a b, (coordAverage f a b z)^2) ≤ ∫ z in box a b, (f z)^2 := by
  have hleft := box_integrable_of_continuous ((continuous_coordAverage hf a b).pow 2) a b
  have hright := box_integrable_of_continuous (hf.pow 2) a b
  rw [integral_box_eq a b _ hleft, integral_box_eq a b _ hright]
  exact integral_mono (iterated_integrable a b hleft) (iterated_integrable a b hright)
    (fun y => contraction_section hf a b (hab 0) y)

end KWCCoordContraction
