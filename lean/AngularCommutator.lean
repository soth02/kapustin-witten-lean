import AngularLiftInterface

/-! # Packet 033 — the angular commutator

The rotation-generator commutator for the angular lift of packet 033:

    D_j (angularLift k v) - D_k (angularLift j v) = n_j D_k v - n_k D_j v

on the ray `z = polarR r u`, for an actual core correction `v` and `0 < r`.  No commutator
premise, no Hessian-symmetry hypothesis and no core membership of the lift is assumed: the
Hessian term cancels by Mathlib's `second_derivative_symmetric` applied to the smooth slot
scalar `slotFun v a`, and the remaining bracket is the honest differential of the tangential
field `Vfield`, computed from the review-032 radius calculus. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularLift033B

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 0. The second differential of a smooth scalar, and its symmetry -/

theorem hasFDerivAt_fderiv {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (z : SpatialPoint) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
  (((hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)) z).hasFDerivAt

/-- **Schwarz, with no extra hypothesis.**  Smoothness of the slot scalar alone. -/
theorem sndFDeriv_symm {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (z v w : SpatialPoint) :
    fderiv ℝ (fderiv ℝ f) z v w = fderiv ℝ (fderiv ℝ f) z w v :=
  second_derivative_symmetric (f' := fderiv ℝ f)
    (fun y => (hf.differentiable (by simp) y).hasFDerivAt) (hasFDerivAt_fderiv hf z) v w

/-! ## 1. The differential of the tangential field `Vfield` -/

/-- The differential of `V_k y = spatialR y • e_k - ncoord k y • y`, off the origin. -/
noncomputable def VfieldCLM (k : Fin 3) (z : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint :=
  ((1 / (2 * spatialR z)) • radSqCLM z).smulRight (Pi.single k (1 : ℝ) : SpatialPoint)
    - (ncoord k z • ContinuousLinearMap.id ℝ SpatialPoint + (ncoordCLM k z).smulRight z)

theorem hasFDerivAt_Vfield (k : Fin 3) {z : SpatialPoint} (hz : 0 < spatialR z) :
    HasFDerivAt (Vfield k) (VfieldCLM k z) z := by
  have h1 : HasFDerivAt (fun y : SpatialPoint => spatialR y • (Pi.single k (1 : ℝ) : SpatialPoint))
      (((1 / (2 * spatialR z)) • radSqCLM z).smulRight (Pi.single k (1 : ℝ) : SpatialPoint)) z :=
    (hasFDerivAt_spatialR hz).smul_const _
  have h2 : HasFDerivAt (fun y : SpatialPoint => ncoord k y • y)
      (ncoord k z • ContinuousLinearMap.id ℝ SpatialPoint + (ncoordCLM k z).smulRight z) z :=
    (hasFDerivAt_ncoord k hz).smul (hasFDerivAt_id z)
  have hfun : Vfield k
      = fun y : SpatialPoint =>
          spatialR y • (Pi.single k (1 : ℝ) : SpatialPoint) - ncoord k y • y := rfl
  rw [hfun, VfieldCLM]
  exact h1.sub h2

/-! ## 2. The two scalar values of the differential on the ray -/

/-- Tangency: the radial differential kills `V_j` on the ray. -/
theorem radSqCLM_Vfield (j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    radSqCLM (polarR r u) (Vfield j (polarR r u)) = 0 := by
  have hT := tangent_frame_orthogonal j u
  rw [Vfield_polarR j hr u]
  simp only [radSqCLM_apply, coords_smul, projTangent_single_apply, polarR_smul_apply]
  linear_combination 2 * r ^ 2 * hT

/-- The frame differential: `D V_j (ncoord k) = δ_jk - n_j n_k`, reusing review-032. -/
theorem ncoordCLM_Vfield (k j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    ncoordCLM k (polarR r u) (Vfield j (polarR r u))
      = (if j = k then (1 : ℝ) else 0) - (u : E3) j * (u : E3) k := by
  have hz : 0 < spatialR (polarR r u) := by rw [spatialR_polarR u hr]; exact hr
  have h := angularDeriv_ncoord k j hr u
  rw [angularDeriv, ← Vfield_polarR j hr u, (hasFDerivAt_ncoord k hz).fderiv] at h
  exact h

/-! ## 3. The bracket: the antisymmetric part of `D V` on the ray -/

/-- **The bracket identity.**  `(DV_k)(V_j) - (DV_j)(V_k) = n_j • V_k - n_k • V_j`. -/
theorem VfieldCLM_diff (j k : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    VfieldCLM k (polarR r u) (Vfield j (polarR r u))
        - VfieldCLM j (polarR r u) (Vfield k (polarR r u))
      = (u : E3) j • Vfield k (polarR r u) - (u : E3) k • Vfield j (polarR r u) := by
  have h1 := radSqCLM_Vfield j hr u
  have h2 := radSqCLM_Vfield k hr u
  have h3 := ncoordCLM_Vfield k j hr u
  have h4 := ncoordCLM_Vfield j k hr u
  have hnk := ncoord_polarR k hr u
  have hnj := ncoord_polarR j hr u
  have hjk : (if j = k then (1 : ℝ) else 0) = (if k = j then (1 : ℝ) else 0) := by
    by_cases h : j = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh : k = j => h hh.symm)]
  rw [← hjk] at h4
  simp only [VfieldCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, h1, h2, h3, h4, hnk, hnj, smul_zero, zero_smul, zero_sub]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## 4. The differential of a lifted slot -/

theorem angularDeriv_eq_Vfield (f : SpatialPoint → ℝ) (j : Fin 3) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E3) 1) :
    angularDeriv f u r j = fderiv ℝ f (polarR r u) (Vfield j (polarR r u)) := by
  rw [angularDeriv, Vfield_polarR j hr u]

theorem hasFDerivAt_angularLiftSlot {v : SliceCorrection} (hv : SliceCore v) (a : Slot)
    (k : Fin 3) {z : SpatialPoint} (hz : 0 < spatialR z) :
    HasFDerivAt (slotFun (angularLift k v) a)
      ((fderiv ℝ (slotFun v a) z).comp (VfieldCLM k z)
        + (fderiv ℝ (fderiv ℝ (slotFun v a)) z).flip (Vfield k z)) z := by
  have hf := slotFun_contDiff hv a
  have hfun : slotFun (angularLift k v) a
      = fun y : SpatialPoint => fderiv ℝ (slotFun v a) y (Vfield k y) := by
    funext y; exact slotFun_angularLift k v a y
  rw [hfun]
  exact (hasFDerivAt_fderiv hf z).clm_apply (hasFDerivAt_Vfield k hz)

/-- The product rule for the lift, sampled on the ray. -/
theorem angularDeriv_angularLift {v : SliceCorrection} (hv : SliceCore v) (a : Slot)
    (k j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    angularDeriv (slotFun (angularLift k v) a) u r j
      = fderiv ℝ (slotFun v a) (polarR r u)
            (VfieldCLM k (polarR r u) (Vfield j (polarR r u)))
        + fderiv ℝ (fderiv ℝ (slotFun v a)) (polarR r u)
            (Vfield j (polarR r u)) (Vfield k (polarR r u)) := by
  have hz : 0 < spatialR (polarR r u) := by rw [spatialR_polarR u hr]; exact hr
  rw [angularDeriv_eq_Vfield (slotFun (angularLift k v) a) j hr u,
    (hasFDerivAt_angularLiftSlot hv a k hz).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

/-! ## 5. The commutator -/

/-- **The angular commutator.**  Only `SliceCore v` and `0 < r` are assumed. -/
theorem angularDeriv_commutator {v : SliceCorrection} (hv : SliceCore v) (a : Slot)
    (j k : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    angularDeriv (slotFun (KWAngularLift033.angularLift k v) a) u r j
      - angularDeriv (slotFun (KWAngularLift033.angularLift j v) a) u r k
      = (u : E3) j * angularDeriv (slotFun v a) u r k
        - (u : E3) k * angularDeriv (slotFun v a) u r j := by
  have hf := slotFun_contDiff hv a
  have hsym := sndFDeriv_symm hf (polarR r u) (Vfield j (polarR r u)) (Vfield k (polarR r u))
  have hlin : fderiv ℝ (slotFun v a) (polarR r u)
          (VfieldCLM k (polarR r u) (Vfield j (polarR r u)))
        - fderiv ℝ (slotFun v a) (polarR r u)
          (VfieldCLM j (polarR r u) (Vfield k (polarR r u)))
      = (u : E3) j * fderiv ℝ (slotFun v a) (polarR r u) (Vfield k (polarR r u))
        - (u : E3) k * fderiv ℝ (slotFun v a) (polarR r u) (Vfield j (polarR r u)) := by
    rw [← map_sub, VfieldCLM_diff j k hr u, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [angularDeriv_angularLift hv a k j hr u, angularDeriv_angularLift hv a j k hr u,
    angularDeriv_eq_Vfield (slotFun v a) k hr u, angularDeriv_eq_Vfield (slotFun v a) j hr u]
  linarith [hsym, hlin]

end KWAngularLift033B

end

#print axioms KWAngularLift033B.sndFDeriv_symm
#print axioms KWAngularLift033B.VfieldCLM_diff
#print axioms KWAngularLift033B.angularDeriv_commutator
