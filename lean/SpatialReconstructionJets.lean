import PolynomialKWReconstruction

/-! Static reconstruction with only spatial jet hypotheses.
Time-independence of the actual canonical gradient is proved from coordinate slices. -/
noncomputable section
namespace KWSpatialReconstructionJets
open KWStaticKWAlgebra KWStaticKWDerivatives KWStaticKWReconstruction
open KWScalarCoordinateBridge KWPolynomialKWReconstruction

theorem hasCoordDeriv_gradient_time (u : KWCoordinateLaplacian.Point → ℝ)
    (p : Point) (j : Fin 3) :
    HasCoordDeriv (gradient (liftSpatial u) j) p 0 0 := by
  have he : slice (gradient (liftSpatial u) j) p 0 =
      fun _ => gradient (liftSpatial u) j p := by
    fin_cases j <;>
      unfold slice gradient coordDeriv slice liftSpatial spatialPoint <;> simp
  change HasDerivAt _ _ _
  rw [he]
  exact hasDerivAt_const _ _

theorem scalar_all_axes (u : KWCoordinateLaplacian.Point → ℝ) (p : Point)
    (hu : ∀ j : Fin 3, HasCoordDeriv (liftSpatial u) p j.succ
      (gradient (liftSpatial u) j p)) :
    ∀ axis, HasCoordDeriv (liftSpatial u) p axis
      (timeSpatial (fun j => gradient (liftSpatial u) j p) axis) := by
  intro axis
  fin_cases axis
  · simpa [timeSpatial] using hasCoordDeriv_time u p
  · simpa [timeSpatial] using hu 0
  · simpa [timeSpatial] using hu 1
  · simpa [timeSpatial] using hu 2

theorem gradient_all_axes (u : KWCoordinateLaplacian.Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ)
    (hg : ∀ i j : Fin 3, HasCoordDeriv (gradient (liftSpatial u) j) p i.succ (J j i)) :
    ∀ axis j, HasCoordDeriv (gradient (liftSpatial u) j) p axis (timeSpatial (J j) axis) := by
  intro axis j
  fin_cases axis
  · simpa [timeSpatial] using hasCoordDeriv_gradient_time u p j
  · simpa [timeSpatial] using hg 0 j
  · simpa [timeSpatial] using hg 1 j
  · simpa [timeSpatial] using hg 2 j

theorem spatial_finite_root_reconstruction_iff (centers : List (ℝ × ℝ))
    (u : KWCoordinateLaplacian.Point → ℝ) (p : Point) (J : Fin 3 → Fin 3 → ℝ)
    (hu : ∀ j : Fin 3, HasCoordDeriv (liftSpatial u) p j.succ
      (gradient (liftSpatial u) j p))
    (hg : ∀ i j : Fin 3, HasCoordDeriv (gradient (liftSpatial u) j) p i.succ (J j i))
    (hmx : J 2 0 = J 0 2) (hmw : J 2 1 = J 1 2) :
    FullKW (connection (liftSpatial u))
      (higgs (liftSpatial u) (polyRe centers) (polyIm centers)) p ↔
      KWCoordinateLaplacian.scalarResidual (potential centers) u (spatialPoint p) = 0 :=
  finite_root_reconstruction_iff centers u p J
    (scalar_all_axes u p hu) (gradient_all_axes u p J hg) hmx hmw

#print axioms hasCoordDeriv_gradient_time
#print axioms spatial_finite_root_reconstruction_iff
end KWSpatialReconstructionJets
