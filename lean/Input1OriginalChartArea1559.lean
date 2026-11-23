import Input1ConeCoordinateVolume1555
import Input1ConeJacobian1557
import Input1ConeProduct1558
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise
namespace Input1OriginalChartArea1559
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

theorem measurable_B : MeasurableSet (B : Set E) := by
  have he : (B : Set E) = Metric.ball 0 1 := by
    ext z
    simp [RegularDistribution1545.B, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact Metric.isOpen_ball.measurableSet

theorem measurable_upper : MeasurableSet upper :=
  (isOpen_lt continuous_const
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)).measurableSet

theorem cone_preimage (A : Set E) :
    Input1ConePatchImage1554.coneRegion (diskCoordinates ⁻¹' A ∩ upper) =
      Input1ConeCoordinateVolume1555.split ⁻¹' ((A ∩ B).prod (Ioo (0 : ℝ) 1)) := by
  ext q
  constructor
  · rintro ⟨hz, ⟨ha, hu⟩, h0, h1⟩
    have ha' : Input1ConePatchImage1554.planar q ∈ A := by
      simpa only [mem_preimage, diskCoordinates_graph] using ha
    exact ⟨⟨ha', hz⟩, h0, h1⟩
  · rintro ⟨⟨ha, hz⟩, h0, h1⟩
    refine ⟨hz, ⟨?_, graph_mem_upper ⟨_, hz⟩⟩, h0, h1⟩
    simpa only [mem_preimage, diskCoordinates_graph] using ha

theorem cone_integral (A : Set E) (hA : MeasurableSet A) :
    (∫⁻ q in Input1ConePatchImage1554.coneRegion (diskCoordinates ⁻¹' A ∩ upper),
      ENNReal.ofReal (q 2 ^ 2 / height (Input1ConePatchImage1554.planar q))
      ∂(volume : Measure Space)) =
    ENNReal.ofReal (1 / 3 : ℝ) *
      (∫⁻ z in A ∩ B, ENNReal.ofReal ((height z)⁻¹) ∂(volume : Measure E)) := by
  rw [cone_preimage]
  have hm : Measurable (fun p : E × ℝ => ENNReal.ofReal (p.2 ^ 2 / height p.1)) :=
    ((measurable_snd.pow_const 2).div
      (continuous_height.measurable.comp measurable_fst)).ennreal_ofReal
  have ht := Input1ConeCoordinateVolume1555.measurePreserving_split.setLIntegral_comp_preimage
    ((hA.inter measurable_B).prod (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))) hm
  exact ht.trans (Input1ConeProduct1558.product_radial_integral (A ∩ B)
    (hA.inter measurable_B) inter_subset_right)

theorem original_chart_area :
    Measure.map diskCoordinates area =
      ((volume : Measure E).restrict B).withDensity
        (fun z => ENNReal.ofReal ((height z)⁻¹)) := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_diskCoordinates hA,
    area, Measure.restrict_apply (hA.preimage measurable_diskCoordinates),
    roundArea, Measure.toSphere_apply' (volume : Measure Space)
      ((hA.preimage measurable_diskCoordinates).inter measurable_upper)]
  rw [← Input1ConeJacobian1557.cone_patch_volume
    (diskCoordinates ⁻¹' A ∩ upper)
    ((hA.preimage measurable_diskCoordinates).inter measurable_upper) inter_subset_right,
    cone_integral A hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [hd, ← mul_assoc]
  have hc : (3 : ℝ≥0∞) * ENNReal.ofReal (1 / 3 : ℝ) = 1 := by
    calc
      _ = ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal (1 / 3 : ℝ) := by norm_num
      _ = ENNReal.ofReal ((3 : ℝ) * (1 / 3)) :=
        (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)).symm
      _ = 1 := by norm_num
  norm_num only [Nat.cast_ofNat] at *
  rw [hc, one_mul]
end Input1OriginalChartArea1559
