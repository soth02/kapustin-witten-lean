import Input2CommonAmbientPolar243
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2WeightedPolar1542

theorem weighted_transport (c a : ℝ) (ha : 0 < a) (g : Carrier muX) :
    let Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let sigma : Measure Sigma := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {w : Sigma | 0 < (w : EuclideanSpace ℝ (Fin 3)) 2}
    let point : ℝ → Sigma → X3 := fun r w j =>
      (if j = 0 then c else 0) + r * (w : EuclideanSpace ℝ (Fin 3)) j
    let Q : X3 → ℝ := fun x => (x 0-c)^2 + x 1^2 + x 2^2
    (∫⁻ r in Ioo 0 a, ∫⁻ w, ENNReal.ofReal (‖r • (g : X3 → CValue) (point r w)‖^2 / r) ∂sigma) =
      ∫⁻ x in {x | 0 < Q x ∧ Q x < a^2},
        ENNReal.ofReal (‖(g : X3 → CValue) x‖^2 / Real.sqrt (Q x)) ∂muX := by
  intro Sigma sigma point Q
  classical
  let B : Set X3 := {x | 0 < Q x ∧ Q x < a^2}
  let h : X3 → ℝ≥0∞ := fun x => ENNReal.ofReal (‖(g : X3 → CValue) x‖^2 / Real.sqrt (Q x))
  let W : ℝ × Sigma → ℝ≥0∞ := fun z =>
    (Ioo 0 a).indicator (fun r => ENNReal.ofReal (‖r • (g : X3 → CValue) (point r z.2)‖^2 / r)) z.1
  haveI : IsFiniteMeasure sigma := by dsimp [sigma]; infer_instance
  have hQ : Measurable Q := by dsimp [Q]; fun_prop
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const hQ).inter (measurableSet_lt hQ measurable_const)
  have hh : Measurable h :=
    (((Lp.stronglyMeasurable g).norm.measurable.pow_const 2).div hQ.sqrt).ennreal_ofReal
  have hpoint := Input2WholeBallAmbientPolar229.measurable_polar_point c
  have hW : Measurable W := by
    have hm : Measurable (fun z : ℝ × Sigma =>
        ENNReal.ofReal (‖z.1 • (g : X3 → CValue) (point z.1 z.2)‖^2 / z.1)) :=
      (((measurable_fst.stronglyMeasurable.smul
        ((Lp.stronglyMeasurable g).comp_measurable hpoint)).norm.measurable.pow_const 2).div
          measurable_fst).ennreal_ofReal
    exact hm.indicator (measurableSet_Ioo.preimage measurable_fst)
  have hp := Input2HalfSpacePolar209.halfSpace_polar_measure_preserving c
  have hpt : ∀ (w : Sigma) (r : ℝ), 0 < r →
      W (r,w) = ENNReal.ofReal (r^2) * B.indicator h (point r w) := by
    intro w r hr
    have hqr : Q (point r w) = r^2 :=
      Input2WholeBallAmbientPolar229.polar_sq_radius c r w _ rfl
    have hs : Real.sqrt (Q (point r w)) = r := by
      rw [hqr, Real.sqrt_sq (le_of_lt hr)]
    by_cases hra : r < a
    · have hb : point r w ∈ B := by
        change 0 < Q (point r w) ∧ Q (point r w) < a^2
        rw [hqr]; exact ⟨pow_pos hr 2, by nlinarith⟩
      have hri : r ∈ Ioo 0 a := ⟨hr,hra⟩
      simp only [W, Set.indicator_of_mem hri, Set.indicator_of_mem hb,
        h, hs, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
      rw [← ENNReal.ofReal_mul (sq_nonneg r)]
      congr 1
      ring
    · have hb : point r w ∉ B := by
        intro hb; change 0 < Q (point r w) ∧ Q (point r w) < a^2 at hb
        rw [hqr] at hb; nlinarith [hb.2]
      simp [W, Set.indicator_of_not_mem hb, hra]
  have hd : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ)^2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  have hi : ∀ w : Sigma, Measurable (fun r : Ioi (0 : ℝ) => B.indicator h (point r w)) :=
    fun w => (hh.indicator hB).comp (hp.measurable.comp measurable_prodMk_left)
  have hinner : ∀ w : Sigma, (∫⁻ r, W (r,w)) =
      ∫⁻ r : Ioi (0 : ℝ), B.indicator h (point r w) ∂Measure.volumeIoiPow 2 := by
    intro w
    have hsupp : (fun r => W (r,w)).support ⊆ Ioi 0 := by
      intro r hr
      by_contra hn
      apply hr
      simp only [W]
      exact Set.indicator_of_not_mem (fun hm => hn hm.1) _
    calc
      (∫⁻ r, W (r,w)) = ∫⁻ r in Ioi 0, W (r,w) :=
        (setLIntegral_eq_of_support_subset hsupp).symm
      _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (r^2) * B.indicator h (point r w) :=
        setLIntegral_congr_fun measurableSet_Ioi (ae_of_all _ fun r hr => hpt w r hr)
      _ = ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ)^2) * B.indicator h (point r w)
          ∂Measure.comap Subtype.val (volume : Measure ℝ) :=
        (lintegral_subtype_comap measurableSet_Ioi _).symm
      _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hd (hi w)).symm
  calc
    _ = ∫⁻ r, ∫⁻ w, W (r,w) ∂sigma := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro r
      by_cases hr : r ∈ Ioo 0 a
      · simp only [W, Set.indicator_of_mem hr]
      · simp only [W, Set.indicator_of_not_mem hr, lintegral_zero]
    _ = ∫⁻ z, W z ∂((volume : Measure ℝ).prod sigma) := (lintegral_prod _ hW.aemeasurable).symm
    _ = ∫⁻ z, W z.swap ∂(sigma.prod (volume : Measure ℝ)) := (lintegral_prod_swap W).symm
    _ = ∫⁻ w, ∫⁻ r, W (r,w) ∂(volume : Measure ℝ) ∂sigma :=
      lintegral_prod _ (hW.comp measurable_swap).aemeasurable
    _ = ∫⁻ w, ∫⁻ r : Ioi (0 : ℝ), B.indicator h (point r w) ∂Measure.volumeIoiPow 2 ∂sigma :=
      lintegral_congr hinner
    _ = ∫⁻ z : Sigma × Ioi (0 : ℝ), B.indicator h (point z.2 z.1)
        ∂(sigma.prod (Measure.volumeIoiPow 2)) :=
      (lintegral_prod _ ((hh.indicator hB).comp hp.measurable).aemeasurable).symm
    _ = ∫⁻ x, B.indicator h x ∂muX := hp.lintegral_comp (hh.indicator hB)
    _ = _ := lintegral_indicator hB _
end Input2WeightedPolar1542
