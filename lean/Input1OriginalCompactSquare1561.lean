import Input1OriginalChartArea1559
import Input1PullbackMeasurable1552
import Input1CompactSquareL11560
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Input1OriginalCompactSquare1561
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

noncomputable def LocalSq (f0 : Sphere → V) : Prop :=
  ∀ K : Set Sphere, IsCompact K → K ⊆ upper →
    IntegrableOn (fun p => ‖f0 p‖ ^ 2) K area

noncomputable def compactImage (K : Set E) : Set Sphere :=
  diskCoordinates ⁻¹' K ∩ upper

theorem compactImage_compact (K : Set E) (hK : IsCompact K) (hKB : K ⊆ B) :
    IsCompact (compactImage K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : compactImage K = Set.range (fun z : K => graph ⟨z.val, hKB z.property⟩) := by
    ext p
    constructor
    · rintro ⟨hp, hu⟩
      exact ⟨⟨diskCoordinates p, hp⟩, graph_diskCoordinates p hu⟩
    · rintro ⟨z, rfl⟩
      exact ⟨by simpa only [mem_preimage, diskCoordinates_graph] using z.property,
        graph_mem_upper _⟩
  rw [he]
  exact isCompact_range (continuous_graph.comp (continuous_subtype_val.subtype_mk _))

theorem height_le_one (z : E) (hz : z ∈ B) : height z ≤ 1 := by
  have hs := height_sq z hz
  have hp := height_pos z hz
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

theorem volume_restrict_le_chart :
    (volume : Measure E).restrict B ≤ Measure.map diskCoordinates area := by
  rw [Input1OriginalChartArea1559.original_chart_area]
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure E).restrict B)]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem Input1OriginalChartArea1559.measurable_B] with z hz
  change 1 ≤ ENNReal.ofReal ((height z)⁻¹)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ (height_pos z hz)).mpr (height_le_one z hz))

theorem original_compact_square (f0 : Sphere → V) (hf0 : Measurable f0)
    (hloc : LocalSq f0) (K : Set E) (hK : IsCompact K) (hKB : K ⊆ B) :
    IntegrableOn (fun z => ‖pullback f0 z‖ ^ 2) K volume := by
  have hIm := compactImage_compact K hK hKB
  have hi := hloc (compactImage K) hIm inter_subset_right
  have he : area.restrict (diskCoordinates ⁻¹' K) = area.restrict (compactImage K) := by
    simp only [area, compactImage, Measure.restrict_restrict
      (hK.measurableSet.preimage measurable_diskCoordinates),
      Measure.restrict_restrict ((hK.measurableSet.preimage measurable_diskCoordinates).inter
        Input1OriginalChartArea1559.measurable_upper), inter_assoc, inter_self]
  have hi' : Integrable (fun p => ‖pullback f0 (diskCoordinates p)‖ ^ 2)
      (area.restrict (diskCoordinates ⁻¹' K)) := by
    rw [he]
    apply hi.congr
    filter_upwards [ae_restrict_mem hIm.measurableSet] with p hp
    simp only [pullback, dif_pos (diskCoordinates_mem_B p hp.2), graph_diskCoordinates p hp.2]
  have hm := ((Input1PullbackMeasurable1552.measurable_pullback f0 hf0).norm.pow_const 2)
  have ht : Integrable (fun z => ‖pullback f0 z‖ ^ 2)
      ((Measure.map diskCoordinates area).restrict K) := by
    rw [Measure.restrict_map measurable_diskCoordinates hK.measurableSet]
    exact (integrable_map_measure hm.aestronglyMeasurable
      measurable_diskCoordinates.aemeasurable).mpr hi'
  apply ht.mono_measure
  have hh := Measure.restrict_mono (Subset.refl K) volume_restrict_le_chart
  simpa only [Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKB] using hh
end Input1OriginalCompactSquare1561
