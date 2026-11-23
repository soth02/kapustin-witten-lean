import StaticKWReconstruction
import ScalarCoordinateBridge

/-! Finite-root specialization of actual full KW reconstruction.
Polynomial jets and the three/four coordinate conventions are discharged.
Only actual scalar derivative and mixed-commutation hypotheses remain. -/
noncomputable section
namespace KWPolynomialKWReconstruction
open KWStaticKWAlgebra KWStaticKWDerivatives KWStaticKWReconstruction KWScalarCoordinateBridge

def potential (centers : List (ℝ × ℝ)) (p : KWCoordinateLaplacian.Point) : ℝ :=
  KWPhysicalJetGeometry.planarPotential centers p.1 p.2.1

theorem lifted_residual (centers : List (ℝ × ℝ))
    (u : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    scalarResidual (liftSpatial u) (polyRe centers) (polyIm centers) p =
      KWCoordinateLaplacian.scalarResidual (potential centers) u (spatialPoint p) := by
  unfold scalarResidual laplacian gradient
  change (coordDeriv (fun q => coordDeriv (liftSpatial u) q 1) p 1 +
    coordDeriv (fun q => coordDeriv (liftSpatial u) q 2) p 2 +
    coordDeriv (fun q => coordDeriv (liftSpatial u) q 3) p 3) + _ = _
  rw [spatial_laplacian, polynomial_potential]
  rfl

theorem polynomial_jet (centers : List (ℝ × ℝ)) (U : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ)
    (hU : ∀ axis, HasCoordDeriv U p axis (timeSpatial (fun j => gradient U j p) axis))
    (hg : ∀ axis j, HasCoordDeriv (gradient U j) p axis (timeSpatial (J j) axis)) :
    StaticJet U (polyRe centers) (polyIm centers) (gradient U) p J
      (KWComplexRootPotential.slope centers (p 1) (p 2)).re
      (KWComplexRootPotential.slope centers (p 1) (p 2)).im
      (-(KWComplexRootPotential.slope centers (p 1) (p 2)).im)
      (KWComplexRootPotential.slope centers (p 1) (p 2)).re := by
  refine ⟨hU,hg,?_,?_⟩
  · intro axis
    simpa [timeSpatial] using hasCoordDeriv_polyRe centers p axis
  · intro axis
    simpa [timeSpatial] using hasCoordDeriv_polyIm centers p axis

theorem finite_root_reconstruction_iff (centers : List (ℝ × ℝ))
    (u : KWCoordinateLaplacian.Point → ℝ) (p : Point) (J : Fin 3 → Fin 3 → ℝ)
    (hU : ∀ axis, HasCoordDeriv (liftSpatial u) p axis
      (timeSpatial (fun j => gradient (liftSpatial u) j p) axis))
    (hg : ∀ axis j, HasCoordDeriv (gradient (liftSpatial u) j) p axis (timeSpatial (J j) axis))
    (hmx : J 2 0 = J 0 2) (hmw : J 2 1 = J 1 2) :
    FullKW (connection (liftSpatial u))
      (higgs (liftSpatial u) (polyRe centers) (polyIm centers)) p ↔
      KWCoordinateLaplacian.scalarResidual (potential centers) u (spatialPoint p) = 0 := by
  rw [← lifted_residual centers u p]
  exact reconstruction_iff (liftSpatial u) (polyRe centers) (polyIm centers) p J
    _ _ _ _ (polynomial_jet centers (liftSpatial u) p J hU hg) rfl rfl hmx hmw

theorem finite_root_kw12 (centers : List (ℝ × ℝ))
    (u : KWCoordinateLaplacian.Point → ℝ) (p : Point) (J : Fin 3 → Fin 3 → ℝ)
    (hU : ∀ axis, HasCoordDeriv (liftSpatial u) p axis
      (timeSpatial (fun j => gradient (liftSpatial u) j p) axis))
    (hg : ∀ axis j, HasCoordDeriv (gradient (liftSpatial u) j) p axis (timeSpatial (J j) axis)) :
    kwRow (connection (liftSpatial u) p)
      (higgs (liftSpatial u) (polyRe centers) (polyIm centers) p)
      (derivatives (connection (liftSpatial u)) p)
      (derivatives (higgs (liftSpatial u) (polyRe centers) (polyIm centers)) p) 1 2 =
      ![-KWCoordinateLaplacian.scalarResidual (potential centers) u (spatialPoint p),0,0] := by
  rw [← lifted_residual centers u p]
  exact actual_kw12 (liftSpatial u) (polyRe centers) (polyIm centers) p J
    _ _ _ _ (polynomial_jet centers (liftSpatial u) p J hU hg)

end KWPolynomialKWReconstruction
