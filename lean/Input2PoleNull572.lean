import Input2HchartMap491

set_option autoImplicit false

open MeasureTheory Metric

namespace Input2PoleNull572

/-- The ambient pole set `S = {x | x₀² + x₁² = 0}` in `EuclideanSpace ℝ (Fin 3)` is measurable
(it is closed: the two coordinates are continuous linear projections). -/
theorem measurableSet_poleSet :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 0} := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2) :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2)
  exact (isClosed_eq hc continuous_const).measurableSet

/-- Emptiness step: no point of the open chart box `Ioo 0 1 ×ˢ Ioo 0 (2π)` is sent by the literal
meridian chart of `Input2HchartMap491.hchart_map` into the pole set, since there
`(√(1-b²) cos θ)² + (√(1-b²) sin θ)² = 1 - b² > 0`. -/
theorem chart_preimage_poleSet_inter_box :
    (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])) ⁻¹'
        {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 0} ∩
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hp hb _
  have hx : (Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2) ^ 2 + (Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2) ^ 2 = 0 :=
    hp
  have h1 : 0 < 1 - p.1 ^ 2 := by nlinarith [hb.1, hb.2]
  have e : (Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2) ^ 2 + (Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2) ^ 2 =
      1 - p.1 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1.le]
    linear_combination (1 - p.1 ^ 2) * Real.sin_sq_add_cos_sq p.2
  linarith

theorem pole_null :
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
      {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (n : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (n : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0} = 0 := by
  have hS := measurableSet_poleSet
  -- the set is `Subtype.val ⁻¹' S`; pass to the pushforward under `Subtype.val`
  have h1 : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
      {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (n : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (n : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0} =
      (Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
        {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 0} :=
    (Measure.map_apply measurable_subtype_coe hS).symm
  rw [h1, ← Input2HchartMap491.hchart_map,
    Measure.map_apply Input2HchartMap491.measurable_chart_literal hS,
    Measure.restrict_apply (Input2HchartMap491.measurable_chart_literal hS),
    chart_preimage_poleSet_inter_box, measure_empty]

theorem ae_off_pole :
    ∀ᵐ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}),
      0 < (n : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (n : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
  rw [ae_iff]
  refine measure_mono_null ?_ pole_null
  intro n hn
  exact le_antisymm (not_lt.mp hn) (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Input2PoleNull572
