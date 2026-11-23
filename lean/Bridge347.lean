import GInReg337

/-! Job kernel-root-hgrad-gin-r2-repair-lean-347, first test: the S1 <-> `lap` bridge.
`lap` (HGradGT313.lean:27) of `U d` equals `KWCoordinateLaplacian.laplacian d.scalar` at the
spatial point (ScalarCoordinateBridge.lean:61 `spatial_laplacian`), so S1 reads
`lap (U d) q = - planarPotential * exp (-2 U d q)` on `0 < q 3` (299 Step 1). -/

set_option autoImplicit false

noncomputable section

namespace KWHGradGIn347
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWHGradGT313

theorem lap_eq_coord (f : Point → ℝ) (q : Point) :
    lap f q = KWStaticKWDerivatives.coordDeriv (fun r => KWStaticKWDerivatives.coordDeriv f r 1) q 1 +
      KWStaticKWDerivatives.coordDeriv (fun r => KWStaticKWDerivatives.coordDeriv f r 2) q 2 +
      KWStaticKWDerivatives.coordDeriv (fun r => KWStaticKWDerivatives.coordDeriv f r 3) q 3 := by
  simp only [lap, Fin.sum_univ_three, KWStaticKWReconstruction.gradient]
  rfl

/-- S1 <-> lap bridge (299 Step 1, Lean). -/
theorem lap_U (d : Data) (q : Point) :
    lap (U d) q = KWCoordinateLaplacian.laplacian d.scalar (KWScalarCoordinateBridge.spatialPoint q) := by
  rw [lap_eq_coord]; exact KWScalarCoordinateBridge.spatial_laplacian d.scalar q

theorem lap_U_S1 (d : Data) (hSD : ScalarData d) (q : Point) (hy : 0 < q 3) :
    lap (U d) q = -(KWPolynomialKWReconstruction.potential (roots d)
      (KWScalarCoordinateBridge.spatialPoint q) * Real.exp (-2 * U d q)) := by
  have h := hSD.2.1 (KWScalarCoordinateBridge.spatialPoint q) hy
  unfold KWCoordinateLaplacian.scalarResidual at h
  rw [lap_U]
  have : U d q = d.scalar (KWScalarCoordinateBridge.spatialPoint q) := rfl
  rw [this]; linarith

end KWHGradGIn347
