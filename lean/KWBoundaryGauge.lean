import KWBoundaryModel

noncomputable section
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWKnotEquation
open KWStaticKWDerivatives KWStaticKWReconstruction KWStaticKWAlgebra
open KWScalarCoordinateBridge KWJointC2Reconstruction
open scoped ContDiff

namespace KWBoundaryModel

private theorem algebraic_gauge (g f : Vec) (v w X Y : ℝ)
    (J K : Fin 3 → Fin 3 → ℝ) (hj : J 1 0 = J 0 1) (hk : K 1 0 = K 0 1) :
    KWOperatorConjugation.gaugeS (staticA f) (staticPhi w X Y f)
      (staticA g-staticA f) (staticPhi v X Y g-staticPhi w X Y f)
      (fun axis i k => staticA (fun j => timeSpatial (J j) axis) i k -
        staticA (fun j => timeSpatial (K j) axis) i k) = 0 := by
  ext k
  fin_cases k
  all_goals simp [KWOperatorConjugation.gaugeS,KWOperatorConjugation.cov,
    staticA,staticPhi,bracket,timeSpatial,Matrix.vecHead,Matrix.vecTail,hj,hk] <;> ring

/-- The difference between the straight solution and the model obeys the actual
background gauge row on the region where the other root does not vanish. -/
theorem static_gauge (d : Data) (hs : ScalarSmooth d) (j : Fin 2) (p : KWTargetPerturbation.Point)
    (hp : spatialPoint p ∈ region d j) :
    gaugeRow (model d j) (subtractCorrection (staticBackground d) (model d j)) p = 0 := by
  let m := reference d j
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  have hc : ContDiffAt ℝ 2 d.scalar (spatialPoint p) :=
    (hs.contDiffAt (ho.mem_nhds hp.1)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hm : ContDiffAt ℝ 2 m (spatialPoint p) :=
    (reference_smooth d j _ hp).of_le (WithTop.coe_le_coe.mpr le_top)
  have jet (u : KWCoordinateLaplacian.Point → ℝ) (h : ContDiffAt ℝ 2 u (spatialPoint p))
      (axis i : Fin 4) (k : Fin 3) :
      HasCoordDeriv (fun q => connection (liftSpatial u) q i k) p axis
        (staticA (fun j => timeSpatial (hessian u p j) axis) i k) :=
    hasCoordDeriv_A _ _ _ _ (KWSpatialReconstructionJets.gradient_all_axes _ _ _
      (gradient_spatial_jets u p h) axis) i k
  have der : derivatives (subtractCorrection (staticBackground d) (model d j)).1 p =
      fun axis i k => staticA (fun j => timeSpatial (hessian d.scalar p j) axis) i k -
        staticA (fun j => timeSpatial (hessian m p j) axis) i k := by
    funext axis i k
    exact ((jet d.scalar hc axis i k).sub (jet m hm axis i k)).deriv
  unfold gaugeRow
  rw [der]
  exact algebraic_gauge (fun i => gradient (U d) i p) (fun i => gradient (liftSpatial m) i p)
    (Real.exp (-U d p)) (Real.exp (-liftSpatial m p)) (Pr d p) (KWTargetApproximation.Pi d p)
    _ _ (hessian_symmetric d.scalar p hc 0 1) (hessian_symmetric m p hm 0 1)

end KWBoundaryModel
