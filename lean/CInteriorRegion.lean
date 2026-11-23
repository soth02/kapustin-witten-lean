import CBoxGrid
import CFiniteRank

/-! # The interior region of the physical half-ball is an actual closed box

`restrictAbove R δ` is supported on `K R ∩ {δ ≤ z 2}`.  Because `SpatialPoint`
carries the **supremum** norm, `‖z‖ ≤ R` is literally `|z j| ≤ R` for every
coordinate, so this region is the closed axis-parallel box

`[-R, R] × [-R, R] × [δ, R]`.

Nothing here is an approximation of the region: the identification is an
equality of sets, proved in both directions.

The second half of the file discharges the degenerate range of the parameters
through the **actual empty (null) restriction**, not by changing the old
consumer: when `R ≤ δ` the box is null and `restrictAbove R δ` is literally the
zero operator.  In particular no positivity assumption is added to `R`, and the
range of `R` in `InteriorRestrictionCompact` is untouched.
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace KWCInteriorRegion

open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWCSliceJets KWCSliceCarrier
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCPhysicalSlice KWCBoxGrid
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ## The region and its box description -/

/-- Lower corner of the interior region: `-R` in the two transverse
coordinates, the height cut `δ` in coordinate `2`. -/
def regionLo (R δ : ℝ) : SpatialPoint := fun j => if j = 2 then δ else -R

/-- Upper corner of the interior region: `R` in every coordinate. -/
def regionHi (R : ℝ) : SpatialPoint := fun _ => R

@[simp] theorem regionLo_two (R δ : ℝ) : regionLo R δ 2 = δ := by simp [regionLo]

theorem regionLo_of_ne {R δ : ℝ} {j : Fin 3} (hj : j ≠ 2) : regionLo R δ j = -R := by
  simp [regionLo, hj]

@[simp] theorem regionHi_apply (R : ℝ) (j : Fin 3) : regionHi R j = R := rfl

/-- **The interior region** of the physical half-ball above height `δ`. -/
def interiorRegion (R δ : ℝ) : Set SpatialPoint := physicalBall R ∩ aboveSet δ

theorem mem_interiorRegion {R δ : ℝ} {z : SpatialPoint} :
    z ∈ interiorRegion R δ ↔ (0 < z 2 ∧ ‖z‖ ≤ R) ∧ δ ≤ z 2 := by
  simp only [interiorRegion, Set.mem_inter_iff, aboveSet, Set.mem_setOf_eq, mem_physicalBall]

/-- **The interior region is literally the closed axis-parallel box**
`[-R,R] × [-R,R] × [δ,R]`. -/
theorem interiorRegion_eq_closedBox (R δ : ℝ) (hδ : 0 < δ) :
    interiorRegion R δ = closedBox (regionLo R δ) (regionHi R) := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨⟨hpos, hnorm⟩, hab⟩ := mem_interiorRegion.mp hz
    refine mem_closedBox.mpr fun j => ?_
    have hj : |z j| ≤ R := le_trans (by simpa using norm_le_pi_norm z j) hnorm
    by_cases h2 : j = 2
    · subst h2
      exact ⟨by simpa using hab, le_trans (le_abs_self _) hj⟩
    · rw [regionLo_of_ne h2]
      exact ⟨neg_le_of_abs_le hj, le_of_abs_le hj⟩
  · intro z hz
    have h := mem_closedBox.mp hz
    have h2 := h 2
    rw [regionLo_two] at h2
    have hR : 0 ≤ R := le_trans (le_of_lt hδ) (le_trans h2.1 h2.2)
    refine mem_interiorRegion.mpr ⟨⟨lt_of_lt_of_le hδ h2.1, ?_⟩, h2.1⟩
    refine (pi_norm_le_iff_of_nonneg hR).mpr fun j => ?_
    rw [Real.norm_eq_abs, abs_le]
    by_cases hj : j = 2
    · subst hj
      exact ⟨by linarith [h2.1, hδ], h2.2⟩
    · have := h j
      rw [regionLo_of_ne hj] at this
      exact ⟨this.1, this.2⟩

theorem measurableSet_interiorRegion (R δ : ℝ) : MeasurableSet (interiorRegion R δ) :=
  (measurableSet_physicalBall R).inter (measurableSet_aboveSet δ)

/-- The interior region is inside the half-ball and inside the open half-space. -/
theorem interiorRegion_subset_ball (R δ : ℝ) : interiorRegion R δ ⊆ physicalBall R :=
  fun _ hz => hz.1

theorem interiorRegion_subset_spatialH (R δ : ℝ) : interiorRegion R δ ⊆ spatialH :=
  fun _ hz => hz.1.1

/-! ## The physical measure agrees with volume on the interior region -/

theorem physicalMeasure_le_volume (R : ℝ) :
    physicalMeasure R ≤ (volume : Measure SpatialPoint) := by
  refine le_trans Measure.restrict_le_self ?_
  rw [spatialMeasure]
  exact Measure.restrict_le_self

/-- **On any measurable subset of the interior region the physical measure is
the ordinary Lebesgue measure**: both extra restrictions are vacuous there. -/
theorem restrict_physicalMeasure_eq {R δ : ℝ} {s : Set SpatialPoint} (hs : MeasurableSet s)
    (hsub : s ⊆ interiorRegion R δ) :
    (physicalMeasure R).restrict s = (volume : Measure SpatialPoint).restrict s := by
  rw [physicalMeasure, spatialMeasure, Measure.restrict_restrict hs,
    Measure.restrict_restrict (hs.inter (measurableSet_physicalBall R))]
  congr 1
  apply Set.Subset.antisymm
  · exact fun z hz => hz.1.1
  · intro z hz
    exact ⟨⟨hz, interiorRegion_subset_ball R δ (hsub hz)⟩,
      interiorRegion_subset_spatialH R δ (hsub hz)⟩

/-! ## The degenerate range: the actual empty restriction -/

/-- When `R ≤ δ` the interior box is **null** — its height side `[δ, R]` is
degenerate. -/
theorem volume_interiorRegion_eq_zero (R δ : ℝ) (hδ : 0 < δ) (hR : R ≤ δ) :
    volume (interiorRegion R δ) = 0 := by
  rw [interiorRegion_eq_closedBox R δ hδ, volume_closedBox]
  apply Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3))
  rw [regionLo_two, regionHi_apply, ENNReal.ofReal_eq_zero]
  linarith

theorem physicalMeasure_interiorRegion_eq_zero (R δ : ℝ) (hδ : 0 < δ) (hR : R ≤ δ) :
    physicalMeasure R (interiorRegion R δ) = 0 :=
  le_antisymm (le_trans (physicalMeasure_le_volume R _)
    (le_of_eq (volume_interiorRegion_eq_zero R δ hδ hR))) (zero_le _)

/-- **The actual empty restriction.**  For `R ≤ δ` the interior part of the
physical restriction is literally the zero operator — the reconstruction is
carried by a null set.  This discharges the degenerate range of `R` (including
every nonpositive `R`) without touching the statement consumed downstream. -/
theorem restrictAbove_eq_zero (R δ : ℝ) (hδ : 0 < δ) (hR : R ≤ δ) :
    restrictAbove R δ = 0 := by
  ext X
  have hnull : ∀ᵐ z ∂(physicalMeasure R), z ∉ interiorRegion R δ := by
    rw [ae_iff]
    simpa using physicalMeasure_interiorRegion_eq_zero R δ hδ hR
  filter_upwards [restrictAbove_represents R δ X, ae_mem_physicalBall R, hnull,
    Lp.coeFn_zero PhysicalValue 2 (physicalMeasure R)] with z h1 h2 h3 h4
  rw [h1, ContinuousLinearMap.zero_apply, h4, Pi.zero_apply]
  have hz : z ∉ aboveSet δ := fun hc => h3 ⟨h2, hc⟩
  rw [aboveWeight, Set.indicator_of_not_mem hz, zero_smul]

/-- The compactness of the interior restriction in the degenerate range,
proved rather than assumed. -/
theorem isCompactOperator_restrictAbove_of_le (R δ : ℝ) (hδ : 0 < δ) (hR : R ≤ δ) :
    IsCompactOperator (restrictAbove R δ) := by
  rw [restrictAbove_eq_zero R δ hδ hR]
  exact isCompactOperator_zero

end KWCInteriorRegion

#print axioms KWCInteriorRegion.interiorRegion_eq_closedBox
#print axioms KWCInteriorRegion.restrict_physicalMeasure_eq
#print axioms KWCInteriorRegion.restrictAbove_eq_zero
#print axioms KWCInteriorRegion.isCompactOperator_restrictAbove_of_le
