import MatrixKWReconstruction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Local joint C2 regularity supplies the actual reconstruction jets.
The scalar is supplied; neither existence nor boundary regularity is asserted. -/
noncomputable section
namespace KWJointC2Reconstruction
open KWStaticKWDerivatives KWStaticKWReconstruction KWScalarCoordinateBridge
open scoped Topology

def direction (i : Fin 3) : KWCoordinateLaplacian.Point :=
  ![(1,0,0), (0,1,0), (0,0,1)] i

def spatialLine (p : Point) (i : Fin 3) (t : ℝ) : KWCoordinateLaplacian.Point :=
  spatialPoint (Function.update p i.succ t)

theorem spatialLine_center (p : Point) (i : Fin 3) :
    spatialLine p i (p i.succ) = spatialPoint p := by simp [spatialLine]

theorem hasDerivAt_spatialLine (p : Point) (i : Fin 3) (t : ℝ) :
    HasDerivAt (spatialLine p i) (direction i) t := by
  fin_cases i
  · simpa [spatialLine, spatialPoint, direction] using
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t (p 2)).prodMk (hasDerivAt_const t (p 3)))
  · simpa [spatialLine, spatialPoint, direction] using
      (hasDerivAt_const t (p 1)).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t (p 3)))
  · simpa [spatialLine, spatialPoint, direction] using
      (hasDerivAt_const t (p 1)).prodMk ((hasDerivAt_const t (p 2)).prodMk (hasDerivAt_id t))

theorem hasCoordDeriv_of_differentiable (u : KWCoordinateLaplacian.Point → ℝ)
    (p : Point) (i : Fin 3) (hu : DifferentiableAt ℝ u (spatialPoint p)) :
    HasCoordDeriv (liftSpatial u) p i.succ (fderiv ℝ u (spatialPoint p) (direction i)) := by
  have h := hu.hasFDerivAt.comp_hasDerivAt_of_eq (p i.succ)
    (hasDerivAt_spatialLine p i (p i.succ)) (spatialLine_center p i).symm
  simpa [HasCoordDeriv, slice, liftSpatial, spatialLine, Function.comp_def] using h

theorem gradient_eq_fderiv (u : KWCoordinateLaplacian.Point → ℝ)
    (p : Point) (j : Fin 3) (hu : DifferentiableAt ℝ u (spatialPoint p)) :
    gradient (liftSpatial u) j p = fderiv ℝ u (spatialPoint p) (direction j) :=
  (hasCoordDeriv_of_differentiable u p j hu).deriv

theorem scalar_spatial_jets (u : KWCoordinateLaplacian.Point → ℝ) (p : Point)
    (hu : ContDiffAt ℝ 2 u (spatialPoint p)) :
    ∀ j : Fin 3, HasCoordDeriv (liftSpatial u) p j.succ (gradient (liftSpatial u) j p) := by
  intro j
  have hd := hu.differentiableAt (by norm_num)
  rw [gradient_eq_fderiv u p j hd]
  exact hasCoordDeriv_of_differentiable u p j hd

/-- Rows are gradient components; columns are differentiating directions. -/
def hessian (u : KWCoordinateLaplacian.Point → ℝ) (p : Point) (j i : Fin 3) : ℝ :=
  fderiv ℝ (fderiv ℝ u) (spatialPoint p) (direction i) (direction j)

theorem gradient_spatial_jets (u : KWCoordinateLaplacian.Point → ℝ) (p : Point)
    (hu : ContDiffAt ℝ 2 u (spatialPoint p)) (i j : Fin 3) :
    HasCoordDeriv (gradient (liftSpatial u) j) p i.succ (hessian u p j i) := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ u) (spatialPoint p) :=
    hu.fderiv_right (by norm_num)
  have hd := hc.differentiableAt (by norm_num)
  have hl := hd.hasFDerivAt.comp_hasDerivAt_of_eq (p i.succ)
    (hasDerivAt_spatialLine p i (p i.succ)) (spatialLine_center p i).symm
  have heval := hl.clm_apply (hasDerivAt_const (p i.succ) (direction j))
  have hlocal : ∀ᶠ t in 𝓝 (p i.succ), ContDiffAt ℝ 2 u (spatialLine p i t) := by
    have ht := (hasDerivAt_spatialLine p i (p i.succ)).continuousAt.tendsto
    rw [spatialLine_center] at ht
    exact ht.eventually (hu.eventually (by norm_num))
  have he : slice (gradient (liftSpatial u) j) p i.succ =ᶠ[𝓝 (p i.succ)]
      (fun t => fderiv ℝ u (spatialLine p i t) (direction j)) := by
    filter_upwards [hlocal] with t ht
    exact gradient_eq_fderiv u (Function.update p i.succ t) j
      (ht.differentiableAt (by norm_num))
  have hvalue : HasDerivAt (fun t => fderiv ℝ u (spatialLine p i t) (direction j))
      (hessian u p j i) (p i.succ) := by
    simpa [hessian, Function.comp_def] using heval
  exact hvalue.congr_of_eventuallyEq he

theorem hessian_symmetric (u : KWCoordinateLaplacian.Point → ℝ) (p : Point)
    (hu : ContDiffAt ℝ 2 u (spatialPoint p)) (i j : Fin 3) :
    hessian u p j i = hessian u p i j := by
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (direction i) (direction j)

theorem matrix_finite_root_iff (centers : List (ℝ × ℝ))
    (u : KWCoordinateLaplacian.Point → ℝ) (p : Point)
    (hu : ContDiffAt ℝ 2 u (spatialPoint p)) :
    KWMatrixKWReconstruction.MatrixFullKW (connection (liftSpatial u))
      (higgs (liftSpatial u) (polyRe centers) (polyIm centers)) p ↔
      KWCoordinateLaplacian.scalarResidual (KWPolynomialKWReconstruction.potential centers)
        u (spatialPoint p) = 0 :=
  KWMatrixKWReconstruction.spatial_matrix_finite_root_iff centers u p (hessian u p)
    (scalar_spatial_jets u p hu) (gradient_spatial_jets u p hu)
    (hessian_symmetric u p hu 0 2) (hessian_symmetric u p hu 1 2)

end KWJointC2Reconstruction
