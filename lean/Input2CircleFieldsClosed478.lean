import CircleFields445
import FibreContinuity1454

set_option autoImplicit false

open MeasureTheory Metric
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2CircleFieldsClosed478

theorem literal_circle_fields_closed
    (Dt : ℝ → Vec → Vec)
    (hDt : ∀ (t : ℝ) (v : Vec), Dt t v = ![v 0,
      (Real.cos t ^ 2 - Real.sin t ^ 2) * v 1 - (2 * Real.sin t * Real.cos t) * v 2,
      (2 * Real.sin t * Real.cos t) * v 1 + (Real.cos t ^ 2 - Real.sin t ^ 2) * v 2])
    (Gt : ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGt : ∀ (t : ℝ) (w : Fin 8 → Vec), Gt t w = ![Dt t (w 0),
      Dt t (Real.cos t • w 1 - Real.sin t • w 2), Dt t (Real.sin t • w 1 + Real.cos t • w 2),
      Dt t (w 3), Dt t (w 4),
      Dt t (Real.cos t • w 5 - Real.sin t • w 6), Dt t (Real.sin t • w 5 + Real.cos t • w 6),
      Dt t (w 7)]) :
    ∃ (rhoc : ℝ → C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (W : ℝ → CValue →L[ℂ] CValue),
      Continuous rhoc ∧
      (∀ s : ℝ, MeasurePreserving (rhoc s)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})) ∧
      (∀ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, rhoc 0 n = n) ∧
      (∀ (s t : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), rhoc (s + t) n = rhoc t (rhoc s n)) ∧
      (∀ (s : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), rhoc (s + 2 * Real.pi) n = rhoc s n) ∧
      (∀ (s : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (rhoc s n : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) =
            Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) +
              Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) ∧
        (rhoc s n : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) =
            -(Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3)) +
              Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) ∧
        (rhoc s n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) = (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) ∧
      (∀ (s : ℝ) (z : CValue), W s z = KWPairPrincipal314.complexify
        (Gt s (KWPairPrincipal314.reSlots z)) (Gt s (KWPairPrincipal314.imSlots z))) ∧
      (∀ (s : ℝ) (z : CValue), ‖W s z‖ = ‖z‖) ∧
      W 0 = ContinuousLinearMap.id ℂ CValue ∧
      (∀ s t : ℝ, W (s + t) = (W s).comp (W t)) ∧
      (∀ s : ℝ, W (s + 2 * Real.pi) = W s) ∧
      Continuous W := by
  exact Input2CircleFields445.literal_circle_fields Dt hDt Gt hGt
    (fun W hW => Input2CircleFields445.fibre_rotation_clm_continuous Dt hDt Gt hGt W hW)

end Input2CircleFieldsClosed478
