import Join500
set_option autoImplicit false
noncomputable section
namespace KWNorm506
open KWP3493 KWP7Ball459 KWMinimumTarget KWTargetApproximation KWA3StaticSlices
open KWEnergyStepC3H2Model315 KWEnergyStepC3H2Model315.EP45Typed446
open scoped ContDiff RealInnerProductSpace

noncomputable def spatialCLM : KWStaticKWDerivatives.Point →L[ℝ] KWCoordinateLaplacian.Point :=
  (ContinuousLinearMap.proj 1).prod ((ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3))

theorem scalarDiff_of_smooth (d : Data) (hS : ScalarSmooth d) : ScalarDiff d := by
  intro z hz
  have hu := KWEnergyStepC3H2Model315.DDelta475.contDiffAt_two_of_scalarSmooth d hS
    (KWScalarCoordinateBridge.spatialPoint (insertTime 0 z)) hz
  change DifferentiableAt ℝ (fun p => d.scalar (spatialCLM p)) (insertTime 0 z)
  exact (hu.differentiableAt (by norm_num)).comp _ spatialCLM.differentiableAt

noncomputable def embedCLM : Space →L[ℝ] KWStaticKWDerivatives.Point :=
  ContinuousLinearMap.pi (fun i => Fin.cases 0 (fun j => EuclideanSpace.proj j) i)

theorem embedCLM_apply (q : Space) : embedCLM q = insertTime 0 (spatial q) := by
  ext i
  fin_cases i <;> rfl

theorem embedCLM_center (z : SpatialPoint) : embedCLM (center z) = insertTime 0 z := by
  rw [embedCLM_apply]
  rfl

theorem embedCLM_axis (j : Fin 3) : embedCLM (axis j) = Pi.single j.succ 1 := by
  rw [embedCLM_apply]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [insertTime, Pi.single_apply]
  · simp [insertTime, spatial, axis, EuclideanSpace.single_apply, Pi.single_apply]

theorem fderiv_diffE_axis (d : Data) (hS : ScalarSmooth d) (z : SpatialPoint)
    (hz : 0 < z 2) (j : Fin 3) :
    fderiv ℝ (diffE d) (center z) (axis j) = dgF d z j := by
  have hu := (scalarDiff_of_smooth d hS z hz).hasFDerivAt
  have hv := (Bg2Meas399.U2_differentiableAt (insertTime 0 z) hz).hasFDerivAt
  rw [← embedCLM_center] at hu hv
  have hd := (hu.sub hv).comp (center z) embedCLM.hasFDerivAt
  have he : (fun q => U d (embedCLM q) - U2 (embedCLM q)) = diffE d := by
    funext q
    rw [embedCLM_apply, diffE_insert]
  change HasFDerivAt (fun q => U d (embedCLM q) - U2 (embedCLM q)) _ _ at hd
  rw [he] at hd
  rw [hd.fderiv]
  delta dgF
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, embedCLM_axis, embedCLM_center]

theorem norm_eq_axis_l2 (L : Space →L[ℝ] ℝ) :
    ‖L‖ = Real.sqrt (L (axis 0)^2 + L (axis 1)^2 + L (axis 2)^2) := by
  let v : Space := (WithLp.equiv 2 _).symm (fun j => L (axis j))
  have he : L = innerSL ℝ v := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.ext
    intro q
    have hq := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr q
    conv_lhs => rw [← hq]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    simp [innerSL_apply, PiLp.inner_apply, v, axis, real_inner_comm, mul_comm]
  calc
    ‖L‖ = ‖innerSL ℝ v‖ := congrArg norm he
    _ = ‖v‖ := innerSL_apply_norm ℝ v
    _ = _ := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem normTransport_of_smooth (d : Data) (hS : ScalarSmooth d) : KWTransport500.NormTransport d := by
  intro z hz
  delta GF
  rw [norm_eq_axis_l2]
  simp only [fderiv_diffE_axis d hS z hz]
end KWNorm506
