import CoordinateLaplacian
import StaticKWDerivatives
import ComplexRootPotential

/-! Exact coordinate bridges for static scalar functions and finite complex products.
The equalities of total derivatives follow from equality of slice functions;
they do not themselves assert differentiability of an arbitrary scalar. -/
noncomputable section
namespace KWScalarCoordinateBridge
open KWStaticKWDerivatives

def spatialPoint (p : Point) : KWCoordinateLaplacian.Point := (p 1,p 2,p 3)

def liftSpatial (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) : ℝ :=
  f (spatialPoint p)

theorem hasCoordDeriv_time (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    HasCoordDeriv (liftSpatial f) p 0 0 := by
  simpa [HasCoordDeriv, slice, liftSpatial, spatialPoint] using
    hasDerivAt_const (p 0) (f (p 1,p 2,p 3))

theorem coordDeriv_time (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (liftSpatial f) p 0 = 0 := (hasCoordDeriv_time f p).deriv

theorem coordDeriv_x (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (liftSpatial f) p 1 =
      deriv (KWCoordinateLaplacian.xSlice f (spatialPoint p)) (p 1) := by
  unfold coordDeriv slice liftSpatial spatialPoint KWCoordinateLaplacian.xSlice
  simp

theorem coordDeriv_w (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (liftSpatial f) p 2 =
      deriv (KWCoordinateLaplacian.wSlice f (spatialPoint p)) (p 2) := by
  unfold coordDeriv slice liftSpatial spatialPoint KWCoordinateLaplacian.wSlice
  simp

theorem coordDeriv_y (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (liftSpatial f) p 3 =
      deriv (KWCoordinateLaplacian.ySlice f (spatialPoint p)) (p 3) := by
  unfold coordDeriv slice liftSpatial spatialPoint KWCoordinateLaplacian.ySlice
  simp

theorem second_x (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (fun q => coordDeriv (liftSpatial f) q 1) p 1 =
      deriv (deriv (KWCoordinateLaplacian.xSlice f (spatialPoint p))) (p 1) := by
  unfold coordDeriv slice liftSpatial spatialPoint KWCoordinateLaplacian.xSlice
  simp

theorem second_w (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (fun q => coordDeriv (liftSpatial f) q 2) p 2 =
      deriv (deriv (KWCoordinateLaplacian.wSlice f (spatialPoint p))) (p 2) := by
  unfold coordDeriv slice liftSpatial spatialPoint KWCoordinateLaplacian.wSlice
  simp

theorem second_y (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (fun q => coordDeriv (liftSpatial f) q 3) p 3 =
      deriv (deriv (KWCoordinateLaplacian.ySlice f (spatialPoint p))) (p 3) := by
  unfold coordDeriv slice liftSpatial spatialPoint KWCoordinateLaplacian.ySlice
  simp

theorem spatial_laplacian (f : KWCoordinateLaplacian.Point → ℝ) (p : Point) :
    coordDeriv (fun q => coordDeriv (liftSpatial f) q 1) p 1 +
    coordDeriv (fun q => coordDeriv (liftSpatial f) q 2) p 2 +
    coordDeriv (fun q => coordDeriv (liftSpatial f) q 3) p 3 =
      KWCoordinateLaplacian.laplacian f (spatialPoint p) := by
  rw [second_x, second_w, second_y]
  rfl

def polyRe (centers : List (ℝ × ℝ)) (p : Point) : ℝ :=
  (KWComplexRootPotential.polynomial centers (p 1) (p 2)).re

def polyIm (centers : List (ℝ × ℝ)) (p : Point) : ℝ :=
  (KWComplexRootPotential.polynomial centers (p 1) (p 2)).im

theorem hasCoordDeriv_polyRe (centers : List (ℝ × ℝ)) (p : Point) (axis : Fin 4) :
    HasCoordDeriv (polyRe centers) p axis
      (![0, (KWComplexRootPotential.slope centers (p 1) (p 2)).re,
        -(KWComplexRootPotential.slope centers (p 1) (p 2)).im, 0] axis) := by
  obtain ⟨hxR, _, hwR, _⟩ := KWComplexRootPotential.real_component_jets centers (p 1) (p 2)
  fin_cases axis
  · simpa [HasCoordDeriv, slice, polyRe] using hasDerivAt_const (p 0) (polyRe centers p)
  · simpa [HasCoordDeriv, slice, polyRe] using hxR
  · simpa [HasCoordDeriv, slice, polyRe] using hwR
  · simpa [HasCoordDeriv, slice, polyRe] using hasDerivAt_const (p 3) (polyRe centers p)

theorem hasCoordDeriv_polyIm (centers : List (ℝ × ℝ)) (p : Point) (axis : Fin 4) :
    HasCoordDeriv (polyIm centers) p axis
      (![0, (KWComplexRootPotential.slope centers (p 1) (p 2)).im,
        (KWComplexRootPotential.slope centers (p 1) (p 2)).re, 0] axis) := by
  obtain ⟨_, hxI, _, hwI⟩ := KWComplexRootPotential.real_component_jets centers (p 1) (p 2)
  fin_cases axis
  · simpa [HasCoordDeriv, slice, polyIm] using hasDerivAt_const (p 0) (polyIm centers p)
  · simpa [HasCoordDeriv, slice, polyIm] using hxI
  · simpa [HasCoordDeriv, slice, polyIm] using hwI
  · simpa [HasCoordDeriv, slice, polyIm] using hasDerivAt_const (p 3) (polyIm centers p)

theorem polynomial_potential (centers : List (ℝ × ℝ)) (p : Point) :
    (polyRe centers p)^2+(polyIm centers p)^2 =
      KWPhysicalJetGeometry.planarPotential centers (p 1) (p 2) := by
  simpa [Complex.normSq_apply, polyRe, polyIm, pow_two] using
    KWComplexRootPotential.normSq_polynomial centers (p 1) (p 2)

#print axioms hasCoordDeriv_time
#print axioms spatial_laplacian
#print axioms hasCoordDeriv_polyRe
#print axioms hasCoordDeriv_polyIm
#print axioms polynomial_potential
end KWScalarCoordinateBridge
