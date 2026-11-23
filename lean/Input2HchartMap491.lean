import Input2HchartTwoPi489

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2HchartMap491

/-- The W1476 meridian chart `Q(b,θ)`, literally as in the frozen telescope, is measurable on all of `ℝ × ℝ`
(it is the accepted `Input2HchartTwoPi489.measurable_chart`, restated with the chart written out). -/
theorem measurable_chart_literal :
    Measurable (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])) :=
  Input2HchartTwoPi489.measurable_chart

theorem hchart_map :
    Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) := by
  ext s hs
  rw [Measure.map_apply measurable_chart_literal hs, Measure.map_apply measurable_subtype_coe hs]
  -- the accepted hemisphere formula at the measurable ambient indicator of `s`
  have H := Input2HchartTwoPi489.hchart_sigmaPlus (s.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hs)
  -- left side of `H`: the indicator of `s` along `Subtype.val` is the indicator of `val ⁻¹' s`
  have hl : (∫⁻ n, s.indicator (fun _ => (1 : ℝ≥0∞)) (n : EuclideanSpace ℝ (Fin 3))
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})) =
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
        ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' s) := by
    have he : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        s.indicator (fun _ => (1 : ℝ≥0∞)) (n : EuclideanSpace ℝ (Fin 3))) =
        ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' s).indicator 1 :=
      rfl
    rw [he, lintegral_indicator_one (measurable_subtype_coe hs)]
  rw [hl] at H
  rw [H]
  -- right side of `H`: Tonelli on the open rectangle for the measurable chart indicator
  have ht : (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
      s.indicator (fun _ => (1 : ℝ≥0∞)) ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ∫⁻ b in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        s.indicator (fun _ => (1 : ℝ≥0∞)) ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) :=
    setLIntegral_prod _ (((measurable_const.indicator hs).comp measurable_chart_literal).aemeasurable)
  rw [← ht, ← Measure.volume_eq_prod]
  have he2 : (fun p : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ≥0∞)) ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))) =
      ((fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])) ⁻¹' s).indicator 1 :=
    rfl
  rw [he2, lintegral_indicator_one (measurable_chart_literal hs)]

end Input2HchartMap491
