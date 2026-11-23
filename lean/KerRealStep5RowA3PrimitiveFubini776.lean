import AnalyticShapes713
import KerRealStep5A5Completion754

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KerRealStep5A5Completion754
open scoped ENNReal Topology ContDiff

-- KerReal step-5 row A3.PrimitiveFubini (census kerreal-census-773-86f8b8, PRINTS.txt:48-56).
-- Target: the closed Prop below with NO binders; its pp.fullNames print must equal the census literal of KWSequential713.PrimitiveFubini.
namespace KerRealStep5RowA3PrimitiveFubini776

/-- The literal Hardy coordinate of the accepted 96-slot Euclidean jet. -/
theorem hardy_sq_le_density (v : SliceCorrection) (i : KWRegularityImports.Slot)
    (z : SpatialPoint) :
    (sliceCoefficient v z i / z 2)^2 ≤ KWA3SliceEnergy.spatialDensity v z := by
  have h := PiLp.norm_apply_le (sliceEnergyJet v z) (0, i)
  have hsq : ‖sliceEnergyJet v z (0, i)‖ ^ 2 ≤ ‖sliceEnergyJet v z‖ ^ 2 := by
    nlinarith [norm_nonneg (sliceEnergyJet v z (0, i)), norm_nonneg (sliceEnergyJet v z)]
  simpa only [sliceEnergyJet_hardy, Real.norm_eq_abs, sq_abs, sliceEnergyJet_norm_sq] using hsq

theorem coefficient_continuousOn (v : SliceCorrection) (i : KWRegularityImports.Slot)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH) :
    ContinuousOn (fun z => sliceCoefficient v z i) spatialH := by
  by_cases hi : i.1 = 0
  · simpa only [sliceCoefficient, if_pos hi, sliceValue] using
      (continuous_apply i.2.2).comp_continuousOn
        ((continuous_apply i.2.1).comp_continuousOn hv.continuousOn.fst)
  · simpa only [sliceCoefficient, if_neg hi, sliceValue] using
      (continuous_apply i.2.2).comp_continuousOn
        ((continuous_apply i.2.1).comp_continuousOn hv.continuousOn.snd)

/-- Scalar version of the accepted 754 interval-weight Holder argument.
The endpoint value at zero is never constrained. -/
theorem scalar_weighted_intervalIntegrable (f : ℝ → ℝ)
    (hf : MemLp (fun s => f s / s) 2 rayMeasure) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable f volume 0 y := by
  have hm : MemLp (intervalWeight (1 : Fin 2) y • (fun s => f s / s)) 1 rayMeasure :=
    hf.smul (intervalWeight_mem (1 : Fin 2) hy)
  have hi : Integrable ((Ioc 0 y).indicator f) rayMeasure := by
    convert memLp_one_iff_integrable.mp hm using 1
    funext s
    by_cases hs : s ∈ Ioc 0 y
    · simp [intervalWeight, hs, smul_eq_mul]
      field_simp [ne_of_gt hs.1]
    · simp [intervalWeight, hs]
  have hi' := (integrable_indicator_iff measurableSet_Ioc).mp hi
  have he : rayMeasure.restrict (Ioc 0 y) = volume.restrict (Ioc 0 y) := by
    rw [rayMeasure, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc 0 y ⊆ Ioi (0 : ℝ) from fun _ hx => hx.1)]
  rw [IntegrableOn, he] at hi'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).2 hi'

theorem primitiveFubini : KWSequential713.PrimitiveFubini := by
  intro v i hv he
  have hp : Integrable
      (fun p : Horizontal × ℝ => KWA3SliceEnergy.spatialDensity v (spatialEquiv.symm p))
      (volume.prod rayMeasure) :=
    (spatial_measurePreserving.integrable_comp_emb spatialEquiv.symm.measurableEmbedding).2 he
  have hfib := ((integrable_prod_iff hp.1).mp hp).1
  have hc : ContinuousOn (fun z => sliceCoefficient v z i / z 2) spatialH :=
    (coefficient_continuousOn v i hv).div (continuous_apply 2).continuousOn
      (fun z hz => ne_of_gt hz)
  have hm : AEStronglyMeasurable
      (fun z => sliceCoefficient v z i / z 2) spatialMeasure :=
    hc.aestronglyMeasurable (measurableSet_lt measurable_const (measurable_pi_apply 2))
  have hmp := hm.comp_measurePreserving spatial_measurePreserving
  have hfm := hmp.prodMk_left
  filter_upwards [hfib, hfm] with q hq hqm
  have hqi : Integrable
      (fun s => (sliceCoefficient v (spatialEquiv.symm (q, s)) i /
        (spatialEquiv.symm (q, s)) 2)^2) rayMeasure := by
    apply hq.mono' (hqm.pow 2)
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hardy_sq_le_density v i _
  have h2 := (memLp_two_iff_integrable_sq_norm hqm).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hqi)
  have hw : MemLp (fun s => sliceCoefficient v ![q 0, q 1, s] i / s) 2 rayMeasure := by
    simpa [spatialEquiv_symm, insertHeight] using h2
  intro y hy
  exact scalar_weighted_intervalIntegrable _ hw hy.le

end KerRealStep5RowA3PrimitiveFubini776
