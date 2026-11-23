import A3ConstantPrincipalRows
import PositiveHeightSource

noncomputable section
set_option maxHeartbeats 0
namespace KWA3PhysicalCoefficientData
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports KWMinimumTarget
open KWStaticKWAlgebra KWAlignedAugmentedSource KWTargetSource
open KWA1BackgroundInteraction KWA3ConstantPrincipalRows KWA3ApproximationSmooth
open scoped ContDiff

/-- The zeroth-order coefficient is the actual linear background interaction;
its smoothness is derived from the background, not supplied separately. -/
theorem physicalCoefficient_smooth (B : Correction) (hB : SmoothCorrection B) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalCoefficient B) halfSpace :=
  boundedInteraction.contDiff.comp_contDiffOn hB

/-- One radius gives the actual smooth approximation coefficient and forcing,
using only valid data and the supplied scalar smoothness. -/
theorem small_actual_coefficient_source_smooth (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalCoefficient (approximation d s)) halfSpace ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalForcing (approximation d s)) halfSpace := by
  obtain ⟨rb,hrb,hb⟩ := small_approximation_smooth d hd hs
  obtain ⟨re,hre,he⟩ := KWPositiveHeightSource.source_joint_smooth d hd hs
  refine ⟨min rb re,lt_min hrb hre,?_⟩
  intro s hs'
  refine ⟨physicalCoefficient_smooth _ (hb s (hs'.trans_le (min_le_left _ _))),?_⟩
  have hsrc : ContDiffOn ℝ (∞ : WithTop ℕ∞) (approximationSource d s) halfSpace := by
    intro p hp
    exact ((he s (hs'.trans_le (min_le_right _ _)) p hp).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  apply contDiffOn_pi.mpr
  intro r
  have hz : physicalForcing (approximation d s) = zeroGauge (approximationSource d s) := by
    funext p
    exact KWAlignedAugmentedSource.augmented_zero _ p
  rw [hz]
  fin_cases r
  · exact (contDiffOn_pi.mp hsrc) 0
  · exact (contDiffOn_pi.mp hsrc) 1
  · exact (contDiffOn_pi.mp hsrc) 2
  · exact (contDiffOn_pi.mp hsrc) 3
  · exact (contDiffOn_pi.mp hsrc) 4
  · exact (contDiffOn_pi.mp hsrc) 5
  · exact (contDiffOn_pi.mp hsrc) 6
  · exact contDiffOn_const

end KWA3PhysicalCoefficientData
