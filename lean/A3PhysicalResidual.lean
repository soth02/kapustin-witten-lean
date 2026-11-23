import A3PhysicalRoundtrip
import A3ActualAlignedUniqueness

noncomputable section
namespace KWA3PhysicalResidual
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1Operator KWA3PhysicalRoundtrip
open KWA1JetCoefficients

/-- Only physical equations and affine gauge are used. This transports
their zero output; it does not assert metric covariance of KW. -/
theorem physical_equations_aligned_residual (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (v : Correction)
    (he : EquationsOn d s v) (hga : GaugeOn d s v) :
    ∀ p ∈ halfSpace, residual d 0 s (alignedCorrection d s v) p = 0 := by
  intro p hp
  have hfp : alignment d s p ∈ halfSpace := by
    simpa only [halfSpace,Set.mem_setOf_eq,alignment_height] using hp
  have hz := (augmented_zero_iff (approximation d s) v (alignment d s p)).mpr
    ⟨he _ hfp,hga _ hfp⟩
  change weightedOutput 0 (coordinatePullback (alignment d s)
    (augmentedSource (approximation d s) (inverseCorrection d s (alignedCorrection d s v)))) p = 0
  rw [inverse_after_aligned d s hg v]
  change (weight 0 (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
    (augmentedSource (approximation d s) v (alignment d s p)) = 0
  rw [hz,map_zero,smul_zero]

theorem competitor_aligned_residual (d : Data) (r : ℝ) (s : Amplitude)
    (hg : ValidGeometry d s) (v : Correction) (hv : Competitor d r s v) :
    ∀ p ∈ halfSpace, residual d 0 s (alignedCorrection d s v) p = 0 :=
  physical_equations_aligned_residual d s hg v hv.2.2.1 hv.2.1

end KWA3PhysicalResidual
