import KerRealPompeiuDisk789
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! KC-int slice Tonelli (planner unit kernel/228/KCI-tonelli).
For an a.e.-measurable `F : SpatialPoint → ℝ≥0∞`, the lower integral over the
literal upper half-space measure `spatialMeasure` equals the iterated integral
over heights `y > 0` of the horizontal integral over `ζ : ℂ`.
Route: the change of variables `heightPlane227_measurePreserving`, reproved
inline from Mathlib following the 789 pattern (the 789 theorems are not cited), Tonelli `lintegral_prod` on
`volume.restrict (Ioi 0) ⊗ volume` on `Fin 2 → ℝ`, then
`Complex.volume_preserving_equiv_pi` on each horizontal slice. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntTonelli227
open MeasureTheory
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open scoped ENNReal

/-- Height/plane splitting of the literal carrier `Fin 3 → ℝ`, reproved here
from Mathlib (not cited from 789, per the planner contract). -/
noncomputable def heightPlaneEquiv227 : SpatialPoint ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

theorem heightPlaneEquiv227_symm_apply (tq : ℝ × (Fin 2 → ℝ)) :
    heightPlaneEquiv227.symm tq = ![tq.2 0, tq.2 1, tq.1] := by
  ext j
  fin_cases j <;>
    simp [heightPlaneEquiv227, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth, Fin.succAboveCases]
  exact congrArg tq.2 (Fin.ext rfl)

theorem heightPlane227_preimage :
    heightPlaneEquiv227.symm ⁻¹' spatialH =
      (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (Fin 2 → ℝ)) := by
  ext tq
  simp [heightPlaneEquiv227_symm_apply, spatialH]

theorem heightPlane227_measurePreserving :
    MeasurePreserving heightPlaneEquiv227.symm
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Fin 2 → ℝ)))
      spatialMeasure := by
  have h : MeasurePreserving heightPlaneEquiv227.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have hr := h.restrict_preimage_emb heightPlaneEquiv227.symm.measurableEmbedding spatialH
  rw [heightPlane227_preimage] at hr
  change MeasurePreserving heightPlaneEquiv227.symm
    (((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))).restrict
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ)) (volume.restrict spatialH) at hr
  simpa only [spatialMeasure, ← Measure.prod_restrict, Measure.restrict_univ] using hr

/-- Horizontal slice step: for any `G : (Fin 2 → ℝ) → ℝ≥0∞` (no measurability
needed), the plane integral equals the integral over `ℂ` in coordinates
`(re, im)`. -/
theorem plane_lintegral_complex227 (G : (Fin 2 → ℝ) → ℝ≥0∞) :
    ∫⁻ q : Fin 2 → ℝ, G q = ∫⁻ ζ : ℂ, G ![ζ.re, ζ.im] := by
  rw [← Complex.volume_preserving_equiv_pi.lintegral_comp_emb
    Complex.measurableEquivPi.measurableEmbedding G]
  simp only [Complex.measurableEquivPi_apply]

theorem spatial_lintegral_slices227 (F : SpatialPoint → ℝ≥0∞)
    (hF : AEMeasurable F spatialMeasure) :
    ∫⁻ z, F z ∂spatialMeasure =
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℂ, F ![ζ.re, ζ.im, y] := by
  have hmp := heightPlane227_measurePreserving
  rw [← hmp.lintegral_comp_emb
    heightPlaneEquiv227.symm.measurableEmbedding F]
  have hFc : AEMeasurable (fun tq => F (heightPlaneEquiv227.symm tq))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Fin 2 → ℝ))) :=
    hF.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  rw [lintegral_prod _ hFc]
  refine lintegral_congr (fun y => ?_)
  rw [plane_lintegral_complex227]
  refine lintegral_congr (fun ζ => ?_)
  simp [heightPlaneEquiv227_symm_apply]

/-- Arbitrary-argument consuming example: the theorem applied at a generic
`F` and hypothesis, with the guard kept as a real hypothesis. -/
example (F : SpatialPoint → ℝ≥0∞) (hF : AEMeasurable F spatialMeasure) :
    ∫⁻ z, F z ∂spatialMeasure =
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℂ, F ![ζ.re, ζ.im, y] :=
  spatial_lintegral_slices227 F hF

end KerRealKCIntTonelli227
