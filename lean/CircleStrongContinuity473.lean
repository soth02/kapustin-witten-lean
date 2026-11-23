import LpContinuity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory

namespace Input2CircleStrongContinuity473

theorem circle_strong_continuity
    (rhoc : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hrhoc : Continuous rhoc)
    (hmp : ∀ s : ℝ, MeasurePreserving (rhoc s)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hW : Continuous W)
    (U : ℝ → Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hU : ∀ (s : ℝ) (f : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})),
      U s f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}]
        fun x => W s (f (rhoc s x))) :
    ∀ x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}),
      Continuous (fun s : ℝ => U s x) := by
  haveI : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  intro x
  exact LpContinuity.continuous_of_representative _ rhoc hrhoc hmp W hW U hU x

end Input2CircleStrongContinuity473
