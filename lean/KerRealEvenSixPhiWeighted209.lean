import KerRealEvenSixJeBound203

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixPhiWeighted209
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports

/-- Pointwise: the height-divided even-six source is bounded by twice the sector-2
energy density (two slots of 776 `slot_energy_le`, at the literal 1161 slot identities). -/
theorem source_heightDivide_sq_le (f : Field) (z : SpatialPoint) :
    ‖heightDivide 1 (fun q => pair (co 2 3 f q) (co 2 2 f q)) z‖^2 ≤
      2 * KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z := by
  have hD := KerRealTraceEnergy776.slot_energy_le (decode (proj 2 f)) z (1, (0, 0)) 2
  have hC := KerRealTraceEnergy776.slot_energy_le (decode (proj 2 f)) z (0, (3, 0)) 2
  simp only [KerRealEvenSixReconstruction1161.proj_two_three,
    KerRealEvenSixReconstruction1161.proj_two_two] at hD hC
  have hD' := (le_add_of_nonneg_right (sq_nonneg _)).trans hD
  have hC' := (le_add_of_nonneg_right (sq_nonneg _)).trans hC
  have hnorm : ‖heightDivide 1 (fun q => pair (co 2 3 f q) (co 2 2 f q)) z‖^2 =
      (co 2 3 f z / z 2)^2 + (co 2 2 f z / z 2)^2 := by
    rw [KerRealEvenSixJeBound203.pairValue_norm_sq]
    simp [heightDivide, pair, div_eq_inv_mul]
  rw [hnorm]
  linarith

/-- The height-divided source is a.e.-strongly measurable for spatialMeasure
(continuous on spatialH, the measurable set spatialMeasure is restricted to). -/
theorem source_heightDivide_aesm (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    AEStronglyMeasurable (heightDivide 1 (fun q => pair (co 2 3 f q) (co 2 2 f q)))
      spatialMeasure := by
  have hs := KerRealEvenSixReconstruction1161.primitive_input_smooth f hf
  have hcE : ContinuousOn (fun q => pair (co 2 3 f q) (co 2 2 f q)) spatialH :=
    ContDiffOn.continuousOn hs
  have hinv : ContinuousOn (fun z : SpatialPoint => (z 2 ^ 1)⁻¹) spatialH :=
    ((continuous_apply 2).pow 1).continuousOn.inv₀
      (fun z hz => pow_ne_zero 1 (show (0 : ℝ) < z 2 from hz).ne')
  have hc : ContinuousOn (heightDivide 1 (fun q => pair (co 2 3 f q) (co 2 2 f q)))
      spatialH := hinv.smul hcE
  have hms : MeasurableSet spatialH := by
    show MeasurableSet {z : SpatialPoint | 0 < z 2}
    exact measurableSet_lt measurable_const (measurable_pi_apply 2)
  exact hc.aestronglyMeasurable hms

/-- Weighted source membership from the energy alone. -/
theorem source_heightDivide_memLp (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    MemLp (heightDivide 1 (fun q => pair (co 2 3 f q) (co 2 2 f q))) 2 spatialMeasure := by
  have hm := source_heightDivide_aesm f hf
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine Integrable.mono' (hE.const_mul 2) ((hm.norm.pow 2)) (ae_of_all _ (fun z => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact source_heightDivide_sq_le f z

/-- Norm identity for the second height division, valid at every point (totalized inverse). -/
theorem heightDivide_two_norm_sq (g : SpatialPoint → PairValue) (z : SpatialPoint) :
    ‖heightDivide 2 g z‖^2 = ‖g z‖^2 / (z 2)^4 := by
  simp only [heightDivide, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem phi_weighted_integrable209 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    Integrable (fun z : SpatialPoint => ‖phi f z‖^2 / (z 2)^4) spatialMeasure := by
  have h1 := source_heightDivide_memLp f hf hE
  have h2 : MemLp (heightDivide 2 (phi f)) 2 spatialMeasure :=
    ((KerRealStep5A5Completion754.hardyPrimitive 2
      (fun q => pair (co 2 3 f q) (co 2 2 f q))).1 h1).1
  have h3 : Integrable (fun z => ‖heightDivide 2 (phi f) z‖^2) spatialMeasure :=
    (memLp_two_iff_integrable_sq_norm h2.1).mp h2
  exact h3.congr (ae_of_all _ (fun z => heightDivide_two_norm_sq (phi f) z))

end KerRealEvenSixPhiWeighted209
