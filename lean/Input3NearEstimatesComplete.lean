import Input3SlopeRemaining
import Input3AngularGradientPhysical

open KWTargetPerturbation Input3PhysicalKernel Input3Shell MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
namespace Input3NearSlope

/-- The actual five near rows of Written 325 satisfy both halves of Written N1
on the original unrestricted horizontal slab for every admissible smooth cutoff. -/
theorem complete {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ A : ℝ, NearEstimates ζ A := by
  obtain ⟨B,hB,h⟩ := Input3GradientSynthesis.angular_sector
  exact near_of_horizontal hB.le h hζ

end Input3NearSlope
