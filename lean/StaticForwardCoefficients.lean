import ScalarGradientDischarge
import A3StaticCore

/-! The actual global static coefficient bound, from the retained scalar
Schauder input. No coercivity, inverse or self-adjointness is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KWStaticForwardCoefficients
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWStaticKWAlgebra KWA1JetCoefficients KWA1ScaledAlgebra KWA1ScaledPolynomial
open KWA3EndStaticCoefficient KWScalarGradientDischarge Set
open scoped ContDiff
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

theorem global_static_field (d : Data) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hS2 : S2 d)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder) :
    ∃ C : ℝ,0≤C ∧ ∀p∈halfSpace,
      ‖p 3 • correctionValue (staticBackground d) p‖≤C := by
  obtain ⟨G,hG,hg⟩ := scaledScalarGradient_of_schauder d hs hS1 hS2 hSch
  obtain ⟨M,_hM,hcomp⟩ := hS2
  exact ⟨G+Real.exp M,by positivity,
    fun p hp=>global_static_field_explicit d G M hG hg hcomp p hp⟩

/-- One coefficient norm bound before all points, including the ordinary
face, both knots and infinity. The finite compact set here is a set of
coefficient VALUES, not a compact spatial support. -/
theorem global_static_coefficients (d : Data) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hS2 : S2 d)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder) :
    ∃ C : ℝ,0≤C ∧ ∀p∈halfSpace,‖staticCoefficients d p‖≤C := by
  obtain ⟨B,hB,hfield⟩ := global_static_field d hs hS1 hS2 hSch
  let F : Background → JetValue→L[ℝ]KWAlignedAugmentedSource.Value :=
    fun Z=>evaluate ((1 : Mat),1,0,Z)
  have hF : Continuous F := by
    apply evaluate_smooth.continuous.comp
    exact continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Background) B).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp
  rw [static_scaled_map]
  change ‖F (p 3 • correctionValue (staticBackground d) p)‖≤max C 0
  apply (hC _ ?_).trans (le_max_left _ _)
  simpa only [Metric.mem_closedBall,dist_zero_right] using hfield p hp

end KWStaticForwardCoefficients
