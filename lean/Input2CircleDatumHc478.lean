import CircleAction
import CircleStrongContinuity473

set_option autoImplicit false

open MeasureTheory

namespace Input2CircleDatumHc478

theorem datum_of_fields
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
    (h0 : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, rhoc 0 n = n)
    (hadd : ∀ (s t : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      rhoc (s + t) n = rhoc t (rhoc s n))
    (hper : ∀ (s : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      rhoc (s + 2 * Real.pi) n = rhoc s n)
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hWn : ∀ (s : ℝ) (z : EuclideanSpace ℂ (Fin 8 × Fin 3)), ‖W s z‖ = ‖z‖)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 8 × Fin 3)))
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hWper : ∀ s : ℝ, W (s + 2 * Real.pi) = W s)
    (hWc : Continuous W) :
    ∃ D : KWCircle.Datum (F := EuclideanSpace ℂ (Fin 8 × Fin 3))
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}),
      (∀ (s : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), D.rho s n = rhoc s n) ∧
      (∀ s : ℝ, D.W s = W s) ∧
      ∀ x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
            {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}),
        Continuous (fun s : ℝ => D.U s x) := by
  refine ⟨{ rho := fun s => rhoc s, mp := hmp, rho_zero := h0, rho_add := hadd,
            rho_period := hper, W := W, W_norm := hWn, W_zero := hW0, W_add := hWadd,
            W_period := hWper }, fun _ _ => rfl, fun _ => rfl, ?_⟩
  exact Input2CircleStrongContinuity473.circle_strong_continuity rhoc hrhoc hmp W hWc _
    (fun s f => KWCircle.Datum.representative _ s f)

end Input2CircleDatumHc478
