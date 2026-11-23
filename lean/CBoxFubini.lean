import CCoordAverage

/-! # The restricted-box Fubini adapter for coordinate 0

Peels coordinate `0` off the literal `box a b = univ.pi (Ico (a j) (b j))`,
keeping the remaining two coordinates explicitly associated with `1` and `2`
via `Fin.succAbove 0`.  Measure-level first, then the integral form.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCBoxFubini

open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices KWCCoordAverage
open scoped ContDiff ENNReal Topology

/-- The edge measures of the box, coordinate by coordinate. -/
def edgeMeasure (a b : SpatialPoint) : Fin 3 → Measure ℝ :=
  fun j => volume.restrict (Ico (a j) (b j))

instance (a b : SpatialPoint) (j : Fin 3) : SigmaFinite (edgeMeasure a b j) := by
  unfold edgeMeasure; infer_instance

/-- **Measure identity.**  Lebesgue measure restricted to the literal box is the
product of the restricted edge measures. -/
theorem volume_restrict_box (a b : SpatialPoint) :
    (volume : Measure SpatialPoint).restrict (box a b) = Measure.pi (edgeMeasure a b) := by
  unfold box edgeMeasure
  rw [show (volume : Measure SpatialPoint) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from
        volume_pi]
  exact Measure.restrict_pi_pi _ _

/-- The measurable equivalence peeling coordinate `0`. -/
abbrev peel : SpatialPoint ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0

/-- Non-dependent wrapper: re-insert a value at coordinate `0`. -/
def insert0 (t : ℝ) (y : Fin 2 → ℝ) : SpatialPoint := Fin.insertNth 0 t y

theorem peel_symm_apply (p : ℝ × (Fin 2 → ℝ)) : peel.symm p = insert0 p.1 p.2 := rfl

@[simp] theorem insert0_zero (t : ℝ) (y : Fin 2 → ℝ) : insert0 t y 0 = t := by
  simp [insert0]

@[simp] theorem insert0_succ (t : ℝ) (y : Fin 2 → ℝ) (k : Fin 2) :
    insert0 t y k.succ = y k := by
  simp [insert0, Fin.insertNth_apply_succAbove]

/-- The measure on the remaining two coordinates.  For `j : Fin 2`, `j.succ`
is `1` or `2`, so the two surviving coordinates stay explicitly associated with
`1` and `2`; `Fin.succAbove 0 = Fin.succ` records that. -/
def restMeasure (a b : SpatialPoint) : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun j : Fin 2 => edgeMeasure a b j.succ)

instance (a b : SpatialPoint) : SigmaFinite (restMeasure a b) := by
  unfold restMeasure; infer_instance

theorem succAbove_zero_eq_succ (j : Fin 2) : Fin.succAbove 0 j = j.succ := by
  simp

/-- **Restricted-box Fubini, coordinate 0 innermost.**  The integral over the
literal box equals the iterated integral with the `0`-edge inside. -/
theorem integral_box_eq (a b : SpatialPoint) (G : SpatialPoint → ℝ)
    (hG : Integrable G (Measure.pi (edgeMeasure a b))) :
    (∫ z in box a b, G z)
      = ∫ y, (∫ t, G (insert0 t y) ∂(edgeMeasure a b 0)) ∂(restMeasure a b) := by
  have hmp : MeasurePreserving (peel : SpatialPoint → ℝ × (Fin 2 → ℝ))
      (Measure.pi (edgeMeasure a b)) ((edgeMeasure a b 0).prod (restMeasure a b)) := by
    have := measurePreserving_piFinSuccAbove (edgeMeasure a b) (0 : Fin 3)
    simpa [peel, restMeasure] using this
  have hcompose : ((fun p => G (peel.symm p)) ∘ (peel : SpatialPoint → ℝ × (Fin 2 → ℝ))) = G := by
    funext z; exact congrArg G (peel.symm_apply_apply z)
  have hInt : Integrable (fun p => G (peel.symm p))
      ((edgeMeasure a b 0).prod (restMeasure a b)) :=
    (hmp.integrable_comp_emb peel.measurableEmbedding).mp (by rw [hcompose]; exact hG)
  have hcomp : (∫ z, G z ∂(Measure.pi (edgeMeasure a b)))
      = ∫ p, G (peel.symm p) ∂((edgeMeasure a b 0).prod (restMeasure a b)) := by
    have h := hmp.integral_comp' (fun p => G (peel.symm p))
    rw [show (fun x : SpatialPoint => G (peel.symm (peel x))) = G from hcompose] at h
    exact h
  rw [volume_restrict_box, hcomp, integral_prod_symm _ hInt]
  rfl

end KWCBoxFubini
