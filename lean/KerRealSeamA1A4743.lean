import CutoffEstimate743

/-! The A4 export has exactly its frozen closed type. A1 is not asserted here. -/
set_option autoImplicit false
noncomputable section
namespace KerRealSeamA1A4743
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem cutoff_multiplier_bound : ∃ M : ℝ, ∀ (n : ℕ) (z : SpatialPoint),
    z ∈ spatialH → |cutoffMultiplier (cutoff n) z| ≤ M := by
  obtain ⟨B, hB, hb⟩ := transition_deriv_bound
  obtain ⟨D, hD, hd⟩ := radial_fderiv_bound
  let K := 2 * B + 2 * D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨3 * K^2, fun n z hz => ?_⟩
  have he : cutoffMultiplier (cutoff n) z =
      ∑ j : Fin 3, (spatialCoordDeriv (cutoff n) z j * z 2)^2 := by
    simp only [cutoffMultiplier, mul_pow, Finset.sum_mul]
  rw [he, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  calc
    _ ≤ ∑ _j : Fin 3, K^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hh := cutoff_derivative_height_bound B D hB hD hb hd n z hz j
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    _ = 3 * K^2 := by simp

/-- A4 (713 IMPORT-NEEDS row A4; AnalyticShapes713.lean:149-157). -/
theorem cutoffEnergy : KWSequential713.CutoffEnergy := by
  intro X
  refine ⟨cutoff, fun n => ⟨cutoff_smooth n, cutoff_compact n,
    cutoff_tsupport n, cutoff_bounds n⟩, cutoff_tendsto, ?_⟩
  obtain ⟨M, hM⟩ := cutoff_multiplier_bound
  apply cutoff_error_tendsto X cutoff M
  · intro n
    exact (cutoff_multiplier_continuous n).aestronglyMeasurable
  · intro n
    have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
      ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
    exact hH.mono (fun z hz => hM n z hz)
  · have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
      ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
    filter_upwards [hH] with z hz
    exact tendsto_const_nhds.congr'
      ((cutoff_multiplier_eventually_zero z hz).mono (fun _ h => h.symm))

end KerRealSeamA1A4743
