import KerRealScalarLocalLaplacian912
set_option autoImplicit false
noncomputable section
namespace KerRealLaplacianConsumer912
open KWA3StaticSlices KWA3SliceCore KWSequential713 KWJoinObjects796 KWTargetApproximation
open KerRealScalarLocalLaplacian912

theorem consume_exact (d : Data) (hs : KWMinimumTarget.ScalarData d) (M : ℝ)
    (hM : WeightBound d.a M (weight d)) (c : SpatialPoint) (hc : c ∈ spatialH) :
    ∀ z ∈ coordinateBall c (c 2/2),
      |coordinateLaplacian (scalarOnSlice d) z| ≤ 4*Real.exp (2*M)/(c 2)^2 :=
  scalar_local_laplacian d hs M hM c hc

/-- The original S2 supplier chooses M once, before the centre and sampled point. -/
theorem original_s2_consumer (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ∃ M : ℝ, WeightBound d.a M (weight d) ∧
      ∀ c ∈ spatialH, ∀ z ∈ coordinateBall c (c 2/2),
        |coordinateLaplacian (scalarOnSlice d) z| ≤ 4*Real.exp (2*M)/(c 2)^2 := by
  obtain ⟨M, hM⟩ := KerRealStep5RowA6S2Weight776.s2Weight d hs.1 hs.2.2.1
  exact ⟨M, hM, fun c hc => consume_exact d hs M hM c hc⟩

end KerRealLaplacianConsumer912
