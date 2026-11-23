import MinimumTarget
import FermiResidualAlgebra

/-! Actual scalar and polynomial jets for the Fermi algebra. The scalar is
the supplied smooth background, all gradient/Hessian entries are canonical
derivatives, and the polynomial rates are actual coordinate derivatives.
No array of scalar jets, Cauchy--Riemann relation, or mixed-partial equality
is assumed. These results do not identify the physical bent source with
the nonholonomic source array; that geometric covariance remains separate. -/
noncomputable section
namespace KWTargetFermiScalarJets
open KWTargetPerturbation (halfSpace)
open KWTargetApproximation KWMinimumTarget
open KWStaticKWAlgebra KWStaticKWDerivatives KWStaticKWReconstruction
open KWScalarCoordinateBridge
open scoped Topology ContDiff

private theorem scalarC2 (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) :
    ContDiffAt ℝ 2 d.scalar (spatialPoint p) := by
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  have hsp : spatialPoint p ∈ scalarHalfSpace := hp
  exact (hs.contDiffAt (ho.mem_nhds hsp)).of_le (WithTop.coe_le_coe.mpr le_top)

private theorem polynomial_rates (d : Data) (p : Point) :
    coordDeriv (Pr d) p 1 = (KWComplexRootPotential.slope (roots d) (p 1) (p 2)).re ∧
    coordDeriv (Pi d) p 1 = (KWComplexRootPotential.slope (roots d) (p 1) (p 2)).im ∧
    coordDeriv (Pr d) p 2 = -(KWComplexRootPotential.slope (roots d) (p 1) (p 2)).im ∧
    coordDeriv (Pi d) p 2 = (KWComplexRootPotential.slope (roots d) (p 1) (p 2)).re := by
  exact ⟨(hasCoordDeriv_polyRe (roots d) p 1).deriv,
    (hasCoordDeriv_polyIm (roots d) p 1).deriv,
    (hasCoordDeriv_polyRe (roots d) p 2).deriv,
    (hasCoordDeriv_polyIm (roots d) p 2).deriv⟩

/-- The entire static jet interface is constructed from actual scalar
regularity and the actual two-root polynomial. Its time entries are zero
because the scalar, its canonical gradient, and polynomial are time independent. -/
theorem canonical_static_jet (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) :
    StaticJet (U d) (Pr d) (Pi d) (gradient (U d)) p
      (KWJointC2Reconstruction.hessian d.scalar p)
      (coordDeriv (Pr d) p 1) (coordDeriv (Pi d) p 1)
      (coordDeriv (Pr d) p 2) (coordDeriv (Pi d) p 2) := by
  obtain ⟨hxr,hxi,hwr,hwi⟩ := polynomial_rates d p
  rw [hxr,hxi,hwr,hwi]
  have hu := scalarC2 d hs p hp
  exact KWPolynomialKWReconstruction.polynomial_jet (roots d) (U d) p
    (KWJointC2Reconstruction.hessian d.scalar p)
    (KWSpatialReconstructionJets.scalar_all_axes d.scalar p
      (KWJointC2Reconstruction.scalar_spatial_jets d.scalar p hu))
    (KWSpatialReconstructionJets.gradient_all_axes d.scalar p
      (KWJointC2Reconstruction.hessian d.scalar p)
      (KWJointC2Reconstruction.gradient_spatial_jets d.scalar p hu))

/-- The exact holomorphic and mixed-symmetry premises used by `fermi_rows`.
Physical spatial directions are x,w,y = coordinate indices 1,2,3. -/
theorem holomorphic_and_mixed (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) :
    coordDeriv (Pr d) p 2 = -coordDeriv (Pi d) p 1 ∧
    coordDeriv (Pi d) p 2 = coordDeriv (Pr d) p 1 ∧
    KWJointC2Reconstruction.hessian d.scalar p 2 0 =
      KWJointC2Reconstruction.hessian d.scalar p 0 2 ∧
    KWJointC2Reconstruction.hessian d.scalar p 2 1 =
      KWJointC2Reconstruction.hessian d.scalar p 1 2 := by
  obtain ⟨hxr,hxi,hwr,hwi⟩ := polynomial_rates d p
  have hu := scalarC2 d hs p hp
  exact ⟨by rw [hwr,hxi], by rw [hwi,hxr],
    KWJointC2Reconstruction.hessian_symmetric d.scalar p hu 0 2,
    KWJointC2Reconstruction.hessian_symmetric d.scalar p hu 1 2⟩

/-- Literal directional derivative in the diagonal Fermi coordinate frame:
the time vector is H inverse times the coordinate time vector. This definition
does not assert that a particular geometric chart realizes that frame. -/
def frameDerivative (H : ℝ) (f : Point → ℝ) (p : Point) (axis : Fin 4) : ℝ :=
  if axis = 0 then H⁻¹ * coordDeriv f p 0 else coordDeriv f p axis

/-- Actual directional derivatives of the reconstructed static Higgs
coefficients, which are the scalar coefficients used in the Fermi core. -/
def frameHiggsJets (d : Data) (H : ℝ) (p : Point) : Jets :=
  fun axis i k => frameDerivative H (fun q => (staticBackground d).2 q i k) p axis

/-- The supplied Higgs-jet array in the Fermi algebra is realized by actual
derivatives. This holds for every H (in particular every positive chart factor)
because all time derivatives vanish. It does not identify the physical bent
field or its Cartesian KW source with these frame coefficients. -/
theorem frame_higgs_jets (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) (H : ℝ) :
    frameHiggsJets d H p =
      staticDPhi (Real.exp (-U d p)) (Pr d p) (Pi d p)
        (fun j => gradient (U d) j p) (KWJointC2Reconstruction.hessian d.scalar p)
        (coordDeriv (Pr d) p 1) (coordDeriv (Pi d) p 1)
        (coordDeriv (Pr d) p 2) (coordDeriv (Pi d) p 2) := by
  have hj := canonical_static_jet d hs p hp
  have hD := actualDPhi_eq (U d) (Pr d) (Pi d) (gradient (U d)) p
    (KWJointC2Reconstruction.hessian d.scalar p)
    (coordDeriv (Pr d) p 1) (coordDeriv (Pi d) p 1)
    (coordDeriv (Pr d) p 2) (coordDeriv (Pi d) p 2) hj
  ext axis i k
  change (if axis = 0 then H⁻¹ * actualDPhi (U d) (Pr d) (Pi d) (gradient (U d)) p 0 i k
    else actualDPhi (U d) (Pr d) (Pi d) (gradient (U d)) p axis i k) = _
  rw [hD]
  fin_cases axis <;> simp [staticDPhi]

/-- S1 removes the off-shell scalar defect in row12, separately from all
derivative and holomorphic identifications. No scalar existence is asserted. -/
theorem scalar_jet_zero (d : Data) (hs : ScalarSmooth d) (hS1 : S1 d)
    (p : Point) (hp : p ∈ halfSpace) :
    scalarJet (Real.exp (-U d p)) (Pr d p) (Pi d p)
      (KWJointC2Reconstruction.hessian d.scalar p) = 0 := by
  rw [scalarJet_eq_residual (U d) (Pr d) (Pi d) p
    (KWJointC2Reconstruction.hessian d.scalar p)
    (coordDeriv (Pr d) p 1) (coordDeriv (Pi d) p 1)
    (coordDeriv (Pr d) p 2) (coordDeriv (Pi d) p 2) (canonical_static_jet d hs p hp)]
  exact (KWPolynomialKWReconstruction.lifted_residual (roots d) d.scalar p).trans (hS1 _ hp)

end KWTargetFermiScalarJets
