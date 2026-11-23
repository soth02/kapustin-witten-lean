import SpatialReconstructionJets
import MatrixCoordinateDerivatives

/-! Full KW equations with actual complex matrix-entry derivatives.
The real-coordinate representation is faithful and no field slots are removed. -/
noncomputable section
namespace KWMatrixKWReconstruction
open KWStaticKWAlgebra KWStaticKWDerivatives KWStaticKWReconstruction
open KWMatrixBridge KWMatrixCoordinateDerivatives

def CoordinateDifferentiable (A : Field) (p : Point) : Prop :=
  ∀ axis component k, DifferentiableAt ℝ
    (slice (fun q => A q component k) p axis) (p axis)

def MatrixFullKW (A Phi : Field) (p : Point) : Prop :=
  (∀ i j, matrixKWRow (mapFields (A p)) (mapFields (Phi p))
    (actualMatrixDerivatives A p) (actualMatrixDerivatives Phi p) i j = 0) ∧
  matrixCodivergence (mapFields (A p)) (mapFields (Phi p))
    (actualMatrixDerivatives Phi p) = 0

theorem actual_equations_iff (A Phi : Field) (p : Point)
    (hA : CoordinateDifferentiable A p) (hPhi : CoordinateDifferentiable Phi p) :
    FullKW A Phi p ↔ MatrixFullKW A Phi p := by
  unfold MatrixFullKW
  rw [actualMatrixDerivatives_eq A p hA, actualMatrixDerivatives_eq Phi p hPhi]
  exact full_equations_iff (A p) (Phi p) (derivatives A p) (derivatives Phi p)

theorem reconstructed_differentiable (U Pr Pi : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi (gradient U) p J pxr pxi pwr pwi) :
    CoordinateDifferentiable (connection U) p ∧ CoordinateDifferentiable (higgs U Pr Pi) p := by
  constructor
  · intro axis i k
    exact (hasCoordDeriv_A (gradient U) p axis (fun j => timeSpatial (J j) axis)
      (hj.gradient axis) i k).differentiableAt
  · intro axis i k
    exact (hasCoordDeriv_Phi U Pr Pi (gradient U) p axis
      (timeSpatial (fun j => gradient U j p) axis) (timeSpatial ![pxr,pwr,0] axis)
      (timeSpatial ![pxi,pwi,0] axis) (fun j => timeSpatial (J j) axis)
      (hj.scalar axis) (hj.polynomialReal axis) (hj.polynomialImag axis)
      (hj.gradient axis) i k).differentiableAt

theorem matrix_reconstruction_iff (U Pr Pi : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi (gradient U) p J pxr pxi pwr pwi)
    (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (hmx : J 2 0 = J 0 2) (hmw : J 2 1 = J 1 2) :
    MatrixFullKW (connection U) (higgs U Pr Pi) p ↔ scalarResidual U Pr Pi p = 0 := by
  obtain ⟨hA,hPhi⟩ := reconstructed_differentiable U Pr Pi p J pxr pxi pwr pwi hj
  rw [← actual_equations_iff (connection U) (higgs U Pr Pi) p hA hPhi]
  exact reconstruction_iff U Pr Pi p J pxr pxi pwr pwi hj hcr1 hcr2 hmx hmw

theorem spatial_matrix_finite_root_iff (centers : List (ℝ × ℝ))
    (u : KWCoordinateLaplacian.Point → ℝ) (p : Point) (J : Fin 3 → Fin 3 → ℝ)
    (hu : ∀ j : Fin 3, HasCoordDeriv (KWScalarCoordinateBridge.liftSpatial u) p j.succ
      (gradient (KWScalarCoordinateBridge.liftSpatial u) j p))
    (hg : ∀ i j : Fin 3, HasCoordDeriv (gradient (KWScalarCoordinateBridge.liftSpatial u) j)
      p i.succ (J j i))
    (hmx : J 2 0 = J 0 2) (hmw : J 2 1 = J 1 2) :
    MatrixFullKW (connection (KWScalarCoordinateBridge.liftSpatial u))
      (higgs (KWScalarCoordinateBridge.liftSpatial u)
        (KWScalarCoordinateBridge.polyRe centers) (KWScalarCoordinateBridge.polyIm centers)) p ↔
      KWCoordinateLaplacian.scalarResidual (KWPolynomialKWReconstruction.potential centers) u
        (KWScalarCoordinateBridge.spatialPoint p) = 0 := by
  have hj := KWPolynomialKWReconstruction.polynomial_jet centers
    (KWScalarCoordinateBridge.liftSpatial u) p J
    (KWSpatialReconstructionJets.scalar_all_axes u p hu)
    (KWSpatialReconstructionJets.gradient_all_axes u p J hg)
  obtain ⟨hA,hPhi⟩ := reconstructed_differentiable _ _ _ p J _ _ _ _ hj
  rw [← actual_equations_iff _ _ p hA hPhi]
  exact KWSpatialReconstructionJets.spatial_finite_root_reconstruction_iff centers u p J hu hg hmx hmw

end KWMatrixKWReconstruction
