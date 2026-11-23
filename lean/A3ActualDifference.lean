import A3ActualCarrier
import A3CarrierDifference
import A3ActualOutputLimit

/-! Faithfulness of the aligned linear difference on actual smooth fields.
No static-output integrability or graph-membership premise is required. -/
noncomputable section
namespace KWA3ActualDifference
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWCoreEnergyFinite KWA3EnergyCarrier KWA3OutputL2
open KWWeightedAugmentedSource KWA1IntegralBound KWA1JetCoefficients
open KWA1ActualCoefficients KWA3ActualCarrier KWA3CoreApproximation
open KWA3CutoffBounds KWA3SmoothCoreTools KWA3CarrierDifference
open MeasureTheory Set Filter
open scoped Topology

theorem smooth_difference_coefficients (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace) :
    operatorDifference d s u p=differenceCoefficients d s p (energyJet 0 u p) := by
  have hdiff : DifferentiableAt ℝ (correctionValue u) p :=
    ((hu p hp).differentiableWithinAt (by simp)).differentiableAt
      (halfSpace_open.mem_nhds hp)
  change KWA1Operator.alignedLinear d s u p-KWA1Operator.staticLinear d u p=_
  rw [actual_aligned_coefficients d s hg u p hp hdiff.fst hdiff.snd,
    actual_static_coefficients d u p hp]
  rfl

theorem cutoff_difference_eventually_equal (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace) :
    ∀ᶠ n : ℕ in atTop, operatorDifference d s (cutField u n) p=
      operatorDifference d s u p := by
  filter_upwards [jetError_eventually_zero u hu p hp] with n hn
  have hj : energyJet 0 (cutField u n) p=energyJet 0 u p := sub_eq_zero.mp hn
  rw [smooth_difference_coefficients d s hg _ (cutField_core u hu n).1.contDiffOn p hp,
    smooth_difference_coefficients d s hg u hu p hp,hj]

/-- The core restriction determines the actual aligned difference on every
smooth finite-energy field. There is no `MemLp (staticLinear d u)` input. -/
theorem actual_difference_represents (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (D : EnergyCarrier 0 →L[ℝ] OutputL2)
    (hD : CoreRestriction d s 0 D) (u : Correction)
    (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    RepresentsOutput (operatorDifference d s u) (D (actualCarrier u hu hf)) := by
  apply KWA3ActualOutputLimit.represents_of_pointwise_limit
    (fun n => D (coreElement 0 (cutField u n) (cutField_core u hu n)))
    (D (actualCarrier u hu hf)) (fun n => operatorDifference d s (cutField u n))
    (operatorDifference d s u)
  · exact D.continuous.continuousAt.tendsto.comp (cutoff_coreElements_tendsto u hu hf)
  · intro n
    simpa only [KWA3NormIntegrals.weightedOutput_zero] using hD (cutField u n) (cutField_core u hu n)
  · filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_difference_eventually_equal d s hg u hu p hp] with n hn
    exact congrArg pack hn.symm

theorem actual_difference_memLp (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (D : EnergyCarrier 0 →L[ℝ] OutputL2)
    (hD : CoreRestriction d s 0 D) (u : Correction)
    (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    MemLp (fun p => pack (operatorDifference d s u p)) 2 halfSpaceMeasure :=
  KWA3ActualOutputLimit.represented_memLp _ _ (actual_difference_represents d s hg D hD u hu hf)

end KWA3ActualDifference
