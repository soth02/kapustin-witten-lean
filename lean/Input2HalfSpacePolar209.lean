import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
set_option autoImplicit false
open MeasureTheory Set
namespace Input2HalfSpacePolar209
theorem halfSpace_polar_measure_preserving (c : ℝ) :
    MeasurePreserving
      (fun z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
          (Set.Ioi (0 : ℝ)) =>
        fun j : Fin 3 =>
          (if j = 0 then c else 0) +
            (z.2 : ℝ) * (z.1 : EuclideanSpace ℝ (Fin 3)) j)
      ((((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
          {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}).prod
        (Measure.volumeIoiPow 2))
      ((volume : Measure (Fin 3 → ℝ)).restrict
        {x : Fin 3 → ℝ | 0 < x 2}) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have h_polar :
      MeasurePreserving (homeomorphUnitSphereProd E3).toMeasurableEquiv
        ((volume : Measure E3).comap (↑))
        (((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow 2)) := by
    simpa [E3, Homeomorph.toMeasurableEquiv_coe, finrank_euclideanSpace_fin] using
      (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have h_symm :
      MeasurePreserving (homeomorphUnitSphereProd E3).toMeasurableEquiv.symm
        (((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow 2))
        ((volume : Measure E3).comap (↑)) :=
    MeasurePreserving.symm (homeomorphUnitSphereProd E3).toMeasurableEquiv h_polar
  have h_sub :
      MeasurePreserving (Subtype.val : ({0}ᶜ : Set E3) → E3)
        ((volume : Measure E3).comap (↑))
        (volume : Measure E3) :=
    ⟨measurable_subtype_coe,
      (map_comap_subtype_coe (measurableSet_singleton (0 : E3)).compl (volume : Measure E3)).trans
        (restrict_compl_singleton (0 : E3))⟩
  have h_eucl :
      MeasurePreserving (EuclideanSpace.measurableEquiv (Fin 3))
        (volume : Measure E3)
        (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)
  have h_add :
      MeasurePreserving
        (fun x : Fin 3 → ℝ => (fun j : Fin 3 => if j = 0 then c else 0) + x)
        (volume : Measure (Fin 3 → ℝ))
        (volume : Measure (Fin 3 → ℝ)) :=
    measurePreserving_add_left (volume : Measure (Fin 3 → ℝ))
      (fun j : Fin 3 => if j = 0 then c else 0)
  have h_comp :
      MeasurePreserving
        (fun z : (Metric.sphere (0 : E3) 1) × (Set.Ioi (0 : ℝ)) =>
          fun j : Fin 3 =>
            (if j = 0 then c else 0) + (z.2 : ℝ) * (z.1 : E3) j)
        (((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow 2))
        (volume : Measure (Fin 3 → ℝ)) :=
    ((h_add.comp h_eucl).comp h_sub).comp h_symm
  have h_meas_upper : MeasurableSet {x : Fin 3 → ℝ | 0 < x 2} :=
    measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))
  have h_rest := h_comp.restrict_preimage h_meas_upper
  have h_pre :
      (fun z : (Metric.sphere (0 : E3) 1) × (Set.Ioi (0 : ℝ)) =>
          fun j : Fin 3 =>
            (if j = 0 then c else 0) + (z.2 : ℝ) * (z.1 : E3) j) ⁻¹'
        {x : Fin 3 → ℝ | 0 < x 2} =
      {omega : Metric.sphere (0 : E3) 1 | 0 < (omega : E3) (2 : Fin 3)} ×ˢ Set.univ := by
    ext ⟨omega, R⟩
    simp [mul_pos_iff_of_pos_left R.2.out]
  rw [h_pre, ← Measure.restrict_prod_eq_prod_univ] at h_rest
  exact h_rest
end Input2HalfSpacePolar209
