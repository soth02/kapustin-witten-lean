import Input1DiskSquareTransfer1579
set_option autoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
namespace Input1DiskLocalSq052

theorem disk_weighted_sq (f0 : Sphere → V) (hf0 : Measurable f0)
    (hsq : Input1IntegralWeak1540.LocalSq f0) (K : Set E) (hK : IsCompact K)
    (hKB : K ⊆ B) :
    IntegrableOn (fun z => (height z)⁻¹ * ‖pullback f0 z‖ ^ 2) K := by
  classical
  let L : Set Sphere := {p | diskCoordinates p ∈ K ∧ 0 ≤ p.val 2}
  have hLc : IsClosed L :=
    (hK.isClosed.preimage continuous_diskCoordinates).inter
      (isClosed_le continuous_const
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val))
  have hLu : L ⊆ upper := by
    intro p hp
    have hb := (mem_B_iff (diskCoordinates p)).mp (hKB hp.1)
    change p.val 0 ^ 2 + p.val 1 ^ 2 < 1 at hb
    have hs := Input1UpperGraphGeometry1547.sphere_squares p
    have hn := hp.2
    change 0 < p.val 2
    nlinarith
  have hLs := hsq L hLc.isCompact hLu
  have hi : Integrable (L.indicator (fun p => ‖f0 p‖ ^ 2)) area :=
    (integrable_indicator_iff hLc.measurableSet).mpr hLs
  let g : E → ℝ := K.indicator (fun z => ‖pullback f0 z‖ ^ 2)
  have hg : Measurable g :=
    ((Input1PullbackMeasurable1552.measurable_pullback f0 hf0).norm.pow_const 2).indicator
      hK.measurableSet
  have hc : Integrable (g ∘ diskCoordinates) area := by
    apply hi.congr
    filter_upwards [Input1DiskSquareTransfer1579.ae_area_upper] with p hp
    have he : p ∈ L ↔ diskCoordinates p ∈ K := by
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hp⟩⟩
    simp only [Function.comp_apply, g, Set.indicator_apply]
    rw [Input1DiskSquareTransfer1579.pullback_diskCoordinates f0 p hp]
    simp only [he]
  have hm : Integrable g (Measure.map diskCoordinates area) :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_diskCoordinates.aemeasurable).mpr hc
  rw [Input1OriginalChartArea1559.original_chart_area] at hm
  have hd : Measurable (fun z : E => ENNReal.ofReal ((height z)⁻¹)) :=
    continuous_height.measurable.inv.ennreal_ofReal
  have hw := (integrable_withDensity_iff_integrable_smul' hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hm
  have heq : (fun z : E => (ENNReal.ofReal ((height z)⁻¹)).toReal • g z) =
      K.indicator (fun z => (height z)⁻¹ * ‖pullback f0 z‖ ^ 2) := by
    funext z
    rw [ENNReal.toReal_ofReal
      (inv_nonneg.mpr (show 0 ≤ height z from Real.sqrt_nonneg _)), smul_eq_mul]
    by_cases hz : z ∈ K <;> simp [g, hz]
  rw [heq] at hw
  have hr := (integrable_indicator_iff hK.measurableSet).mp hw
  change Integrable _ ((volume.restrict B).restrict K) at hr
  rw [Measure.restrict_restrict hK.measurableSet, Set.inter_eq_left.mpr hKB] at hr
  exact hr

end Input1DiskLocalSq052
