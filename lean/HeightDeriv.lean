import InverseHeightCore

/-! # Packet 035, helper lane A — the tangential derivative of the inverse-height multiplier -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWSingular035A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Calculus rules for `angularDeriv` (it is `fderiv` at a fixed tangent vector) -/

theorem angularDeriv_add {f g : SpatialPoint → ℝ} {r : ℝ} {u : sphere (0 : E3) 1} {j : Fin 3}
    (hf : DifferentiableAt ℝ f (polarR r u)) (hg : DifferentiableAt ℝ g (polarR r u)) :
    angularDeriv (fun y => f y + g y) u r j = angularDeriv f u r j + angularDeriv g u r j := by
  simp only [angularDeriv]
  rw [fderiv_add hf hg]
  simp

theorem angularDeriv_const_mul {f : SpatialPoint → ℝ} (c : ℝ) {r : ℝ} {u : sphere (0 : E3) 1}
    {j : Fin 3} (hf : DifferentiableAt ℝ f (polarR r u)) :
    angularDeriv (fun y => c * f y) u r j = c * angularDeriv f u r j := by
  simp only [angularDeriv]
  rw [fderiv_const_mul hf]
  simp

theorem angularDeriv_mul {f g : SpatialPoint → ℝ} {r : ℝ} {u : sphere (0 : E3) 1} {j : Fin 3}
    (hf : DifferentiableAt ℝ f (polarR r u)) (hg : DifferentiableAt ℝ g (polarR r u)) :
    angularDeriv (fun y => f y * g y) u r j
      = angularDeriv f u r j * g (polarR r u) + f (polarR r u) * angularDeriv g u r j := by
  simp only [angularDeriv]
  rw [fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem angularDeriv_div {f g : SpatialPoint → ℝ} {r : ℝ} {u : sphere (0 : E3) 1} {j : Fin 3}
    (hf : DifferentiableAt ℝ f (polarR r u)) (hg : DifferentiableAt ℝ g (polarR r u))
    (hgz : g (polarR r u) ≠ 0) :
    angularDeriv (fun y => f y / g y) u r j
      = (angularDeriv f u r j * g (polarR r u) - f (polarR r u) * angularDeriv g u r j)
          / g (polarR r u) ^ 2 := by
  have hinv0 : HasDerivAt (fun t : ℝ => t⁻¹) (-(g (polarR r u) ^ 2)⁻¹) (g (polarR r u)) :=
    hasDerivAt_inv hgz
  have hinv : HasFDerivAt (fun y : SpatialPoint => (g y)⁻¹)
      ((-(g (polarR r u) ^ 2)⁻¹) • fderiv ℝ g (polarR r u)) (polarR r u) :=
    hinv0.comp_hasFDerivAt (polarR r u) hg.hasFDerivAt
  have hmul := hf.hasFDerivAt.mul hinv
  have hfun : (fun y : SpatialPoint => f y / g y) = fun y : SpatialPoint => f y * (g y)⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [hfun]
  simp only [angularDeriv]
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-! ## 2. The two base values -/

theorem angularDeriv_coordFun (i j : Fin 3) {r : ℝ} (u : sphere (0 : E3) 1) :
    angularDeriv (fun y : SpatialPoint => y i) u r j
      = r * ((if i = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) i) := by
  simp only [angularDeriv]
  rw [(hasFDerivAt_coord i (polarR r u)).fderiv]
  simp [coords_smul, projTangent_single_apply]

theorem angularDeriv_spatialR {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) (j : Fin 3) :
    angularDeriv spatialR u r j = 0 := by
  have hz : 0 < spatialR (polarR r u) := by rw [spatialR_polarR u hr]; exact hr
  have hT := tangent_frame_orthogonal j u
  have hr0 : r ≠ 0 := hr.ne'
  have hR : spatialR (polarR r u) = r := spatialR_polarR u hr
  simp only [angularDeriv]
  rw [(hasFDerivAt_spatialR hz).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, radSqCLM_apply, coords_smul,
    projTangent_single_apply, polarR_smul_apply, hR]
  field_simp
  linear_combination (2 * r ^ 2) * hT

/-! ## 3. The tangential derivative of `mu` -/

theorem differentiableAt_num (c0 cX cY : ℝ) {z : SpatialPoint} (hz : 0 < spatialR z) :
    DifferentiableAt ℝ (fun y : SpatialPoint => c0 * spatialR y + cX * y 0 + cY * y 1) z :=
  (((contDiffAt_const.mul (contDiffAt_spatialR hz)).add
      (contDiffAt_const.mul (contDiff_coord 0).contDiffAt)).add
      (contDiffAt_const.mul (contDiff_coord 1).contDiffAt)).differentiableAt (by simp)

theorem angularDeriv_num (c0 cX cY : ℝ) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) (j : Fin 3) :
    angularDeriv (fun y : SpatialPoint => c0 * spatialR y + cX * y 0 + cY * y 1) u r j
      = r * (cX * ((if (0 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 0)
            + cY * ((if (1 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 1)) := by
  have hz : 0 < spatialR (polarR r u) := by rw [spatialR_polarR u hr]; exact hr
  have hR : DifferentiableAt ℝ spatialR (polarR r u) := (contDiffAt_spatialR hz).differentiableAt
    (by simp)
  have h0 : DifferentiableAt ℝ (fun y : SpatialPoint => y 0) (polarR r u) :=
    (hasFDerivAt_coord 0 (polarR r u)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : SpatialPoint => y 1) (polarR r u) :=
    (hasFDerivAt_coord 1 (polarR r u)).differentiableAt
  rw [angularDeriv_add ((hR.const_mul c0).add (h0.const_mul cX)) (h1.const_mul cY),
    angularDeriv_add (hR.const_mul c0) (h0.const_mul cX),
    angularDeriv_const_mul c0 hR, angularDeriv_const_mul cX h0, angularDeriv_const_mul cY h1,
    angularDeriv_spatialR hr u j, angularDeriv_coordFun 0 j u, angularDeriv_coordFun 1 j u]
  ring

theorem angularDeriv_mu (c0 cX cY : ℝ) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) (j : Fin 3)
    (hh : (u : E3) 2 ≠ 0) :
    angularDeriv (mu c0 cX cY) u r j
      = (cX * ((if (0 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 0)
          + cY * ((if (1 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 1)) / (u : E3) 2
        - (c0 + cX * (u : E3) 0 + cY * (u : E3) 1)
            * ((if (2 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 2) / (u : E3) 2 ^ 2 := by
  have hz : 0 < spatialR (polarR r u) := by rw [spatialR_polarR u hr]; exact hr
  have hR : spatialR (polarR r u) = r := spatialR_polarR u hr
  have hr0 : r ≠ 0 := hr.ne'
  have hnum := differentiableAt_num c0 cX cY hz
  have hden : DifferentiableAt ℝ (fun y : SpatialPoint => y 2) (polarR r u) :=
    (hasFDerivAt_coord 2 (polarR r u)).differentiableAt
  have hdz : (fun y : SpatialPoint => y 2) (polarR r u) ≠ 0 := by
    simp only [polarR_smul_apply]
    exact mul_ne_zero hr0 hh
  have hfun : mu c0 cX cY
      = fun y : SpatialPoint => (c0 * spatialR y + cX * y 0 + cY * y 1) / y 2 := by
    funext y; rw [mu_apply]
  rw [hfun, angularDeriv_div hnum hden hdz, angularDeriv_num c0 cX cY hr u j,
    angularDeriv_coordFun 2 j u]
  simp only [polarR_smul_apply, hR]
  field_simp
  ring

/-! ## 4. The product rule for `heightMul` -/

/-- **Provisional — hypothesis retained**: `hh : (u : E3) 2 ≠ 0` (the equatorial case `h = 0`,
where both sides vanish, is not discharged here). -/
theorem angularDeriv_heightMul {v : SliceCorrection} (hv : SliceCore v) (c0 cX cY : ℝ) (a : Slot)
    (j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) (hh : (u : E3) 2 ≠ 0) :
    angularDeriv (slotFun (heightMul c0 cX cY v) a) u r j
      = ((cX * ((if (0 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 0)
            + cY * ((if (1 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 1)) / (u : E3) 2
          - (c0 + cX * (u : E3) 0 + cY * (u : E3) 1)
              * ((if (2 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 2)
              / (u : E3) 2 ^ 2) * slotFun v a (polarR r u)
        + ((c0 + cX * (u : E3) 0 + cY * (u : E3) 1) / (u : E3) 2)
            * angularDeriv (slotFun v a) u r j := by
  have hz : 0 < spatialR (polarR r u) := by rw [spatialR_polarR u hr]; exact hr
  have hm : DifferentiableAt ℝ (mu c0 cX cY) (polarR r u) := by
    refine (contDiffAt_mu c0 cX cY hz ?_).differentiableAt (by simp)
    simp only [polarR_smul_apply]
    exact mul_ne_zero hr.ne' hh
  have hd : DifferentiableAt ℝ (slotFun v a) (polarR r u) :=
    (slotFun_contDiff hv a).differentiable (by simp) (polarR r u)
  have hfun : slotFun (heightMul c0 cX cY v) a = fun z => mu c0 cX cY z * slotFun v a z := by
    funext z; exact slotFun_heightMul c0 cX cY v a z
  rw [hfun, angularDeriv_mul hm hd, angularDeriv_mu c0 cX cY hr u j hh,
    mu_polarR c0 cX cY hr u]

end KWSingular035A

end

#print axioms KWSingular035A.angularDeriv_mu
#print axioms KWSingular035A.angularDeriv_heightMul
