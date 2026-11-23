import Input2CircleFieldsClosed478

set_option autoImplicit false

open MeasureTheory Metric
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2LiteralDatumFields515

theorem literal_datum_fields
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z))) :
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
        ((rhoc s n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 0 + Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 1,
              -(Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 0) + Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 1,
              (n : EuclideanSpace ℝ (Fin 3)) 2]) ∧
      (∀ (s : ℝ) (z : CValue), W s z = Wcs (Real.cos s) (Real.sin s) z) ∧
      (∀ (s : ℝ) (z : CValue), ‖W s z‖ = ‖z‖) ∧
      W 0 = ContinuousLinearMap.id ℂ CValue ∧
      (∀ s t : ℝ, W (s + t) = (W s).comp (W t)) ∧
      (∀ s : ℝ, W (s + 2 * Real.pi) = W s) ∧
      Continuous W := by
  obtain ⟨rhoc, W, hc, hm, hzero, hadd, hperiod, hcoord, hW, hn, hWzero,
    hWadd, hWperiod, hWcontinuous⟩ :=
    Input2CircleFieldsClosed478.literal_circle_fields_closed
      (fun t => Dcs (Real.cos t) (Real.sin t))
      (fun t v => hDcs (Real.cos t) (Real.sin t) v)
      (fun t => Grcs (Real.cos t) (Real.sin t))
      (fun t w => hGrcs (Real.cos t) (Real.sin t) w)
  refine ⟨rhoc, W, hc, hm, hzero, hadd, hperiod, ?_, ?_, hn, hWzero,
    hWadd, hWperiod, hWcontinuous⟩
  · intro s n
    ext i
    fin_cases i
    · exact (hcoord s n).1
    · exact (hcoord s n).2.1
    · exact (hcoord s n).2.2
  · intro s z
    exact (hW s z).trans (hWcs (Real.cos s) (Real.sin s) z).symm

end Input2LiteralDatumFields515
