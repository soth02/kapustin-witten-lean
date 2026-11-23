import A3SliceCore
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact time/spatial splitting of the actual restricted four-dimensional
Lebesgue measure. No assumed change-of-variables identity. -/
noncomputable section
namespace KWA3SliceMeasure
open KWA3StaticSlices KWA3SliceCore KWTargetPerturbation KWTargetEnergy
open KWStaticKWAlgebra MeasureTheory Set
open scoped ENNReal

def spatialMeasure : Measure SpatialPoint := volume.restrict spatialH

instance : SigmaFinite spatialMeasure := by
  unfold spatialMeasure
  infer_instance

def timeSpaceEquiv : Point ≃ᵐ (ℝ × SpatialPoint) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

theorem timeSpaceEquiv_apply (p : Point) :
    timeSpaceEquiv p = (p 0, spatialPart p) := by
  rfl

theorem timeSpaceEquiv_symm_apply (tz : ℝ × SpatialPoint) :
    timeSpaceEquiv.symm tz = insertTime tz.1 tz.2 := by
  simp [timeSpaceEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero, insertTime]

theorem halfSpace_preimage :
    timeSpaceEquiv.symm ⁻¹' halfSpace = (univ : Set ℝ) ×ˢ spatialH := by
  ext tz
  rw [Set.mem_preimage, timeSpaceEquiv_symm_apply]
  change (0 < insertTime tz.1 tz.2 (Fin.succ 2)) ↔ (_ ∧ 0 < tz.2 2)
  simp only [insertTime_succ, Set.mem_univ, true_and]

theorem insertTime_measurePreserving :
    MeasurePreserving (fun tz : ℝ × SpatialPoint => insertTime tz.1 tz.2)
      (volume.prod spatialMeasure) halfSpaceMeasure := by
  have h : MeasurePreserving timeSpaceEquiv.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have hr := h.restrict_preimage_emb timeSpaceEquiv.symm.measurableEmbedding halfSpace
  rw [halfSpace_preimage] at hr
  have heq : (fun tz : ℝ × SpatialPoint => insertTime tz.1 tz.2) = timeSpaceEquiv.symm :=
    funext (fun tz => (timeSpaceEquiv_symm_apply tz).symm)
  rw [heq]
  change MeasurePreserving timeSpaceEquiv.symm
    (((volume : Measure ℝ).prod (volume : Measure SpatialPoint)).restrict
      (univ ×ˢ spatialH)) (volume.restrict halfSpace) at hr
  simpa only [spatialMeasure, halfSpaceMeasure,
    ← Measure.prod_restrict, Measure.restrict_univ] using hr

theorem lintegral_slices (f : Point → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂halfSpaceMeasure =
      ∫⁻ t : ℝ, ∫⁻ z, f (insertTime t z) ∂spatialMeasure := by
  rw [← insertTime_measurePreserving.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp insertTime_measurePreserving.measurable).aemeasurable

theorem integral_slices (f : Point → ℝ) (hf : Integrable f halfSpaceMeasure) :
    ∫ p, f p ∂halfSpaceMeasure =
      ∫ t : ℝ, ∫ z, f (insertTime t z) ∂spatialMeasure := by
  have he : MeasurableEmbedding (fun tz : ℝ × SpatialPoint => insertTime tz.1 tz.2) := by
    have heq : (fun tz : ℝ × SpatialPoint => insertTime tz.1 tz.2) = timeSpaceEquiv.symm :=
      funext (fun tz => (timeSpaceEquiv_symm_apply tz).symm)
    rw [heq]
    exact timeSpaceEquiv.symm.measurableEmbedding
  rw [← insertTime_measurePreserving.integral_comp he f]
  exact integral_prod _ ((insertTime_measurePreserving.integrable_comp hf.aestronglyMeasurable).mpr hf)

/-- The first spatial coordinate cannot replace the actual height coordinate. -/
theorem wrong_height_control :
    timeSpaceEquiv.symm ⁻¹' halfSpace ≠
      (univ : Set ℝ) ×ˢ {z : SpatialPoint | 0 < z 0} := by
  intro h
  have hp : ((0 : ℝ), (![-1, 0, 1] : SpatialPoint)) ∈
      timeSpaceEquiv.symm ⁻¹' halfSpace := by
    rw [halfSpace_preimage]
    constructor
    · trivial
    · change (0 : ℝ) < 1
      norm_num
  rw [h] at hp
  norm_num at hp

end KWA3SliceMeasure
