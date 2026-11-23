import Input1UpperGraphGeometry1547
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Input1ConeCoordinateVolume1555
open KWKerRealSourceBindCore717
abbrev E := Input1UpperGraphGeometry1547.E
noncomputable def planar (q : Space) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0, q 1]
noncomputable def split (q : Space) : E × ℝ := (planar q, q (2 : Fin 3))
noncomputable def assemble (z : E × ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![z.1 0, z.1 1, z.2]
theorem assemble_split (q : Space) : assemble (split q) = q := by
  ext i
  fin_cases i <;> rfl
theorem split_assemble (z : E × ℝ) : split (assemble z) = z := by
  apply Prod.ext
  · ext i; fin_cases i <;> rfl
  · rfl

theorem measurePreserving_split :
    MeasurePreserving split (volume : Measure Space)
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
  have h3 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)
  have hs := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hw := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin 2 → ℝ)))
  have h2 := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
  have hp := h2.prod (MeasurePreserving.id (volume : Measure ℝ))
  convert hp.comp (hw.comp (hs.comp h3)) using 1
  funext q
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl
end Input1ConeCoordinateVolume1555
