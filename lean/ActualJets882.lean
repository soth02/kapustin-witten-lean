import KerRealNestedOperatorCompletion880
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWStaticKWDerivatives KWJointC2Reconstruction
open KerRealFirstOrderDictionary870
open scoped ContDiff
namespace KerRealCovariantSquareCompletion882

theorem scalar_C2 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    ContDiffAt ℝ 2 d.scalar
      (KWScalarCoordinateBridge.spatialPoint (insertTime 0 z)) := by
  exact (hs.1.contDiffAt
    (KerRealA1SmoothPotential846.scalarHalfSpace_open.mem_nhds hz)).of_le
      (WithTop.coe_le_coe.mpr le_top)

theorem actual_static_jet (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    StaticJet (U d) (Pr d) (KWTargetApproximation.Pi d) (gradient (U d))
      (insertTime 0 z) (hessian d.scalar (insertTime 0 z))
      (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).re
      (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).im
      (-(KWComplexRootPotential.slope (roots d) (z 0) (z 1)).im)
      (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).re := by
  have hu := scalar_C2 d hs z hz
  exact KWPolynomialKWReconstruction.polynomial_jet (roots d) (U d) (insertTime 0 z)
    (hessian d.scalar (insertTime 0 z))
    (KWSpatialReconstructionJets.scalar_all_axes d.scalar _
      (scalar_spatial_jets d.scalar _ hu))
    (KWSpatialReconstructionJets.gradient_all_axes d.scalar _ _
      (gradient_spatial_jets d.scalar _ hu))

theorem connection_value (d : Data) (z : SpatialPoint) :
    connectionAt d z = staticA (fun j => gradient (U d) j (insertTime 0 z)) := rfl

theorem higgs_value (d : Data) (z : SpatialPoint) :
    higgsAt d z = staticPhi (Real.exp (-U d (insertTime 0 z)))
      (Pr d (insertTime 0 z)) (KWTargetApproximation.Pi d (insertTime 0 z))
      (fun j => gradient (U d) j (insertTime 0 z)) := rfl

theorem connection_jet (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    coeffD (connectionAt d) j z = staticDA (hessian d.scalar (insertTime 0 z)) j.succ := by
  have H := actualDA_eq _ _ _ _ _ _ _ _ _ _ (actual_static_jet d hs z hz)
  funext i k
  change spatialCoordDeriv
    (fun q => connection (U d) (insertTime 0 q) i k) z j = _
  rw [spatial_derivative_restrict (fun p => connection (U d) p i k) 0 z j]
  exact congrFun (congrFun (congrFun H j.succ) i) k

theorem higgs_jet (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    coeffD (higgsAt d) j z =
      staticDPhi (Real.exp (-U d (insertTime 0 z))) (Pr d (insertTime 0 z))
        (KWTargetApproximation.Pi d (insertTime 0 z))
        (fun l => gradient (U d) l (insertTime 0 z))
        (hessian d.scalar (insertTime 0 z))
        (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).re
        (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).im
        (-(KWComplexRootPotential.slope (roots d) (z 0) (z 1)).im)
        (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).re j.succ := by
  have H := actualDPhi_eq _ _ _ _ _ _ _ _ _ _ (actual_static_jet d hs z hz)
  funext i k
  change spatialCoordDeriv
    (fun q => higgs (U d) (Pr d) (KWTargetApproximation.Pi d) (insertTime 0 q) i k) z j = _
  rw [spatial_derivative_restrict
    (fun p => higgs (U d) (Pr d) (KWTargetApproximation.Pi d) p i k) 0 z j]
  exact congrFun (congrFun (congrFun H j.succ) i) k

theorem scalar_jet_zero (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    scalarJet (Real.exp (-U d (insertTime 0 z))) (Pr d (insertTime 0 z))
      (KWTargetApproximation.Pi d (insertTime 0 z))
      (hessian d.scalar (insertTime 0 z)) = 0 := by
  rw [scalarJet_eq_residual _ _ _ _ _ _ _ _ _ (actual_static_jet d hs z hz)]
  change scalarResidual (KWScalarCoordinateBridge.liftSpatial d.scalar)
    (KWScalarCoordinateBridge.polyRe (roots d))
    (KWScalarCoordinateBridge.polyIm (roots d)) (insertTime 0 z) = 0
  rw [KWPolynomialKWReconstruction.lifted_residual]
  exact hs.2.1 _ hz

end KerRealCovariantSquareCompletion882
