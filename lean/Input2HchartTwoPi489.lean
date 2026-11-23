import AngleTransfer

set_option autoImplicit false
open MeasureTheory Metric
open scoped ENNReal
namespace Input2HchartTwoPi489
open Input2HchartFinal489

theorem hchart_sigmaPlus (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ n, g (n : EuclideanSpace ℝ (Fin 3)) ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
      ∫⁻ b in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) := by
  rw [hchart_sigmaPlus_pi g hg]
  apply lintegral_congr
  intro b
  apply Input2AngleTransfer.periodic_interval
  intro θ
  simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem measurable_chart : Measurable (fun p : ℝ × ℝ => Q p.1 p.2) := by
  apply Continuous.measurable
  apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt.mul (Real.continuous_cos.comp continuous_snd))
  · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt.mul (Real.continuous_sin.comp continuous_snd))
  · exact continuous_fst

theorem chart_measure (N : Set (sphere (0 : E) 1)) (hN : MeasurableSet N) :
    (volume : Measure (ℝ × ℝ))
      ({p : ℝ × ℝ | Q p.1 p.2 ∈ (Subtype.val '' N : Set E)} ∩
        Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) =
    ((volume : Measure E).toSphere.restrict {n : sphere (0 : E) 1 | 0 < (n : E) 2}) N := by
  classical
  let A : Set E := Subtype.val '' N
  have hA : MeasurableSet A := isClosed_sphere.measurableSet.subtype_image hN
  have hpre : MeasurableSet {p : ℝ × ℝ | Q p.1 p.2 ∈ A} := hA.preimage measurable_chart
  have H := hchart_sigmaPlus (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  have hl : (∫⁻ n, A.indicator (fun _ => (1 : ℝ≥0∞)) (n : E)
      ∂((volume : Measure E).toSphere.restrict {n : sphere (0 : E) 1 | 0 < (n : E) 2})) =
      ((volume : Measure E).toSphere.restrict {n : sphere (0 : E) 1 | 0 < (n : E) 2}) N := by
    have he : (fun n : sphere (0 : E) 1 => A.indicator (fun _ => (1 : ℝ≥0∞)) (n : E)) =
        N.indicator (fun _ => 1) := by
      funext n
      have hn : (n : E) ∈ A ↔ n ∈ N := by
        constructor
        · rintro ⟨m, hm, he⟩
          exact (Subtype.val_injective he) ▸ hm
        · intro hn
          exact ⟨n, hn, rfl⟩
      change (if (n : E) ∈ A then (1 : ℝ≥0∞) else 0) = if n ∈ N then 1 else 0
      rw [hn]
    rw [he, lintegral_indicator hN]
    simp
  rw [hl] at H
  rw [Measure.volume_eq_prod]
  rw [H]
  change _ = ∫⁻ b in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
    A.indicator (fun _ => (1 : ℝ≥0∞)) (Q b θ)
  have ht : (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
      A.indicator (fun _ => (1 : ℝ≥0∞)) (Q p.1 p.2) ∂(volume.prod volume)) =
      ∫⁻ b in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        A.indicator (fun _ => (1 : ℝ≥0∞)) (Q b θ) :=
    setLIntegral_prod (fun p : ℝ × ℝ => A.indicator (fun _ => (1 : ℝ≥0∞)) (Q p.1 p.2))
      (((measurable_const.indicator hA).comp measurable_chart).aemeasurable)
  rw [← ht]
  change _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
    A.indicator (fun _ => (1 : ℝ≥0∞)) (Q p.1 p.2) ∂(volume.prod volume)
  have he : (fun p : ℝ × ℝ => A.indicator (fun _ => (1 : ℝ≥0∞)) (Q p.1 p.2)) =
      {p : ℝ × ℝ | Q p.1 p.2 ∈ A}.indicator (fun _ => 1) := rfl
  rw [he, lintegral_indicator hpre]
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply hpre]
  rfl

theorem hchart_null (N : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hN : MeasurableSet N)
    (h0 : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) N = 0) :
    (volume : Measure (ℝ × ℝ))
      ({p : ℝ × ℝ | (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]) ∈
            (Subtype.val '' N : Set (EuclideanSpace ℝ (Fin 3)))} ∩
        Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = 0 := by
  exact (chart_measure N hN).trans h0
end Input2HchartTwoPi489
