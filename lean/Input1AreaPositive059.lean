import Input1DiskSquareTransfer1579
set_option autoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717
namespace Input1AreaPositive059

open Input1UpperGraphGeometry1547

/-- On the open upper hemisphere the disk-chart graph reads back the point
(the `Subtype.val` image of 1547 `graph_diskCoordinates`). -/
theorem graphVec_diskCoordinates (p : Sphere) (hp : p ∈ upper) :
    graphVec (diskCoordinates p) = p.val :=
  congrArg Subtype.val (graph_diskCoordinates p hp)

/-- `area` (717) is the round area restricted to `upper`, for every set. -/
theorem area_apply_upper (t : Set Sphere) : area t = roundArea (t ∩ upper) :=
  Measure.restrict_apply' Input1OriginalChartArea1559.measurable_upper

/-- The unit disk `B` is open. -/
theorem isOpen_B : IsOpen (B : Set E) := by
  have h : IsOpen {x : E | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
  exact h

/-- Chart lower bound from the 1559 density: for an open `U ⊆ B`, the upper area of
`diskCoordinates ⁻¹' U` is at least the Lebesgue measure of `U`, because the
density `(height z)⁻¹` is at least `1` on `B`. -/
theorem volume_le_area_preimage (U : Set E) (hUo : IsOpen U) (hUB : U ⊆ B) :
    (volume : Measure E) U ≤ area (diskCoordinates ⁻¹' U) := by
  have hUm : MeasurableSet U := hUo.measurableSet
  have hmap : area (diskCoordinates ⁻¹' U) = Measure.map diskCoordinates area U :=
    (Measure.map_apply measurable_diskCoordinates hUm).symm
  rw [hmap, Input1OriginalChartArea1559.original_chart_area, withDensity_apply _ hUm]
  have hg : Measurable (fun z : E => ENNReal.ofReal ((height z)⁻¹)) :=
    (continuous_height.measurable.inv).ennreal_ofReal
  have hle : ∀ z ∈ U, (1 : ENNReal) ≤ ENNReal.ofReal ((height z)⁻¹) := by
    intro z hz
    have hpos : 0 < height z := height_pos z (hUB hz)
    have hle1 : height z ≤ 1 := by
      unfold height
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    rw [ENNReal.one_le_ofReal]
    exact (one_le_inv₀ hpos).mpr hle1
  calc (volume : Measure E) U
      = ∫⁻ _ in U, (1 : ENNReal) ∂((volume : Measure E).restrict B) := by
        rw [setLIntegral_const, one_mul, Measure.restrict_apply hUm, Set.inter_eq_left.mpr hUB]
    _ ≤ ∫⁻ z in U, ENNReal.ofReal ((height z)⁻¹) ∂((volume : Measure E).restrict B) :=
        setLIntegral_mono hg hle

/-- FO1p-AREAPOS059: the round upper area of a nonempty open subset of the open upper
hemisphere is positive. Exact statement of the card's STATEMENT.lean. -/
theorem area_pos_of_isOpen (s : Set Sphere) (hs : IsOpen s) (hne : s.Nonempty)
    (hsu : s ⊆ upper) : 0 < area s := by
  obtain ⟨p0, hp0⟩ := hne
  have hu0 : p0 ∈ upper := hsu hp0
  obtain ⟨O, hOo, hOs⟩ := (Topology.IsInducing.subtypeVal.isOpen_iff).mp hs
  have hUo : IsOpen (B ∩ graphVec ⁻¹' O) := isOpen_B.inter (hOo.preimage continuous_graphVec)
  have hmem : diskCoordinates p0 ∈ B ∩ graphVec ⁻¹' O := by
    refine ⟨diskCoordinates_mem_B p0 hu0, ?_⟩
    show graphVec (diskCoordinates p0) ∈ O
    rw [graphVec_diskCoordinates p0 hu0]
    have h : p0 ∈ Subtype.val ⁻¹' O := by rw [hOs]; exact hp0
    exact h
  have hsub : diskCoordinates ⁻¹' (B ∩ graphVec ⁻¹' O) ∩ upper ⊆ s ∩ upper := by
    rintro p ⟨⟨_, hpO⟩, hpu⟩
    refine ⟨?_, hpu⟩
    rw [← hOs]
    show p.val ∈ O
    rw [← graphVec_diskCoordinates p hpu]
    exact hpO
  have hvol : 0 < (volume : Measure E) (B ∩ graphVec ⁻¹' O) :=
    IsOpen.measure_pos (μ := (volume : Measure E)) hUo ⟨_, hmem⟩
  calc (0 : ENNReal) < (volume : Measure E) (B ∩ graphVec ⁻¹' O) := hvol
    _ ≤ area (diskCoordinates ⁻¹' (B ∩ graphVec ⁻¹' O)) :=
        volume_le_area_preimage _ hUo Set.inter_subset_left
    _ = roundArea (diskCoordinates ⁻¹' (B ∩ graphVec ⁻¹' O) ∩ upper) := area_apply_upper _
    _ ≤ roundArea (s ∩ upper) := measure_mono hsub
    _ = area s := (area_apply_upper s).symm

end Input1AreaPositive059
