import A3ActualCarrier
import A3ActualL4
import A3ActualOutputLimit
import A2CompletedQuadratic

noncomputable section
namespace KWA3ActualQuadratic
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWA3EnergyCarrier KWA3OutputL2 KWA2CoreSobolev
open KWA3ActualCarrier KWA3CutoffBounds KWA3HalfSpaceCutoff
open KWA2AlignedQuadratic KWA2QuadraticCoefficients KWA2QuadraticContinuity
open KWWeightedAugmentedSource KWAlignedAugmentedSource MeasureTheory Set Filter
open scoped Topology

theorem cutoff_quadratic_eventually (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u : Correction) (p : Point) (hp : p ∈ halfSpace) :
    ∀ᶠ n in atTop, weightedOutput 0 (alignedQuadratic d s (cutField u n)) p =
      weightedOutput 0 (alignedQuadratic d s u) p := by
  filter_upwards [KWA3ActualL4.cutoff_values_eventually_equal u p hp] with n hn
  rw [weighted_coefficient_core d s 0 _ hg p hp,
    weighted_coefficient_core d s 0 u hg p hp]
  simp only [KWA3NormIntegrals.weightedCorrection_zero]
  rw [hn]

/-- Every continuous quadratic extension with the actual core restriction
represents the actual quadratic output on smooth finite-energy fields. -/
theorem actual_quadratic_represents (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (Q : EnergyCarrier 0 →L[ℝ] EnergyCarrier 0 →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s 0 Q)
    (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    RepresentsOutput (weightedOutput 0 (alignedQuadratic d s u))
      (Q (actualCarrier u hu hf) (actualCarrier u hu hf)) := by
  apply KWA3ActualOutputLimit.represents_of_pointwise_limit
    (fun n => Q (coreElement 0 (cutField u n) (cutField_core u hu n))
      (coreElement 0 (cutField u n) (cutField_core u hu n)))
    _ (fun n => weightedOutput 0 (alignedQuadratic d s (cutField u n))) _
    (diagonal_tendsto Q _ _ (cutoff_coreElements_tendsto u hu hf))
    (fun n => hQ (cutField u n) (cutField_core u hu n))
  have hH : MeasurableSet (halfSpace : Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [ae_restrict_mem hH] with p hp
  apply tendsto_const_nhds.congr'
  filter_upwards [cutoff_quadratic_eventually d s hg u p hp] with n hn
  exact (congrArg pack hn).symm

theorem actual_quadratic_memLp (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (Q : EnergyCarrier 0 →L[ℝ] EnergyCarrier 0 →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s 0 Q)
    (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    MemLp (fun p => pack (weightedOutput 0 (alignedQuadratic d s u) p)) 2 halfSpaceMeasure :=
  KWA3ActualOutputLimit.represented_memLp _ _
    (actual_quadratic_represents d s hg Q hQ u hu hf)

end KWA3ActualQuadratic
