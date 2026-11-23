import ActualJets882
import SquareAlgebra882
import SpatialDerivatives858
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWStaticKWDerivatives KWJointC2Reconstruction
open KerRealFirstOrderDictionary870
open scoped ContDiff
namespace KerRealCovariantSquareCompletion882

theorem actual_square_rows (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (r : Fin 8) (hr : r = 0 ∨ r = 7) :
    rowsOf (KerRealFirstOrderDictionary870.literalH d
      (KerRealFirstOrderDictionary870.literalH d f) z) r =
      -(∑ j : Fin 3,
        (rowD (rowD (fun q => rowsOf (f q)) j) j z r +
        bracket (coeffD (connectionAt d) j z j.succ) (rowsOf (f z) r) +
        (2 : ℝ) • bracket (connectionAt d z j.succ)
          (rowD (fun q => rowsOf (f q)) j z r) +
        bracket (connectionAt d z j.succ)
          (bracket (connectionAt d z j.succ) (rowsOf (f z) r)))) -
      ∑ i : Fin 3, bracket (higgsAt d z i.castSucc)
        (bracket (higgsAt d z i.castSucc) (rowsOf (f z) r)) := by
  let v : SpatialPoint → KerRealTypeIZeroth858.RV := fun q => rowsOf (f q)
  have hdd (j l : Fin 3) : rowD (rowD v l) j z = rowD (rowD v j) l z := by
    funext a k
    unfold rowD v rowsOf
    split_ifs
    all_goals exact KerRealTypeIDerivatives858.field_mixed_commute f hf z hz _ j l
  have hsym := hessian_symmetric d.scalar (insertTime 0 z) (scalar_C2 d hs z hz)
  have H := finite_square (Real.exp (-U d (insertTime 0 z)))
    (Pr d (insertTime 0 z)) (KWTargetApproximation.Pi d (insertTime 0 z))
    (fun j => gradient (U d) j (insertTime 0 z))
    (hessian d.scalar (insertTime 0 z))
    (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).re
    (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).im
    (-(KWComplexRootPotential.slope (roots d) (z 0) (z 1)).im)
    (KWComplexRootPotential.slope (roots d) (z 0) (z 1)).re
    (v z) (fun j => rowD v j z) (fun j l => rowD (rowD v l) j z)
    hdd rfl rfl (hsym 0 1) (hsym 0 2) (hsym 1 2)
    (scalar_jet_zero d hs z hz) r hr
  rw [KerRealNestedOperatorCompletion880.actual_nested_operator_expansion d hs f hf z hz]
  dsimp only
  simpa only [v, connection_jet d hs z hz, higgs_jet d hs z hz,
    connection_value, higgs_value, KerRealTypeIZeroth858.phiSquare] using H

end KerRealCovariantSquareCompletion882
