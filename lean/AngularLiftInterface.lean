import ScalarTangentialIBP

/-! # Packet 033 — the frozen angular-lift interface

The tangential coordinate vector field on the actual `SpatialPoint = Fin 3 → ℝ`

    V_j(z) = spatialR z • Pi.single j 1 - (z j / spatialR z) • z

and the derivative field `angularLift j v`, obtained by applying the differential of every
scalar slot of `v` at `z` to `V_j z`.  Nothing here assumes regularity of `v`, membership of
`angularLift j v` in the core class, or any commutator identity: those are the separate
targets of `AngularLiftCore.lean` and `AngularCommutator.lean`.

Two literal bridges are frozen here:

* `Vfield_polarR` : `V_j (polarR r u) = coords (r • projTangent u (e_j))` for `0 < r`;
* `slotFun_angularLift_polarR` : `slotFun (angularLift j v) a (polarR r u) =
  angularDeriv (slotFun v a) u r j`.

At the origin the division is totalized (`spatialR 0 = 0`, `x / 0 = 0`); nothing below uses a
value of `V_j` at the origin. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularLift033

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The tangential coordinate vector field -/

/-- `V_j z = spatialR z • e_j - (z j / spatialR z) • z`, on the actual carrier. -/
noncomputable def Vfield (j : Fin 3) (z : SpatialPoint) : SpatialPoint :=
  spatialR z • (Pi.single j (1 : ℝ) : SpatialPoint) - (z j / spatialR z) • z

@[simp] theorem Vfield_apply (j : Fin 3) (z : SpatialPoint) (i : Fin 3) :
    Vfield j z i = spatialR z * (if i = j then (1 : ℝ) else 0) - (z j / spatialR z) * z i := by
  simp only [Vfield, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]

/-- **First check of the plan**: on the ray, `V_j` is exactly the scaled projected frame
vector that `angularDeriv` feeds to the differential. -/
theorem Vfield_polarR (j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    Vfield j (polarR r u) = coords (r • projTangent u (EuclideanSpace.single j 1)) := by
  have hR : spatialR (polarR r u) = r := spatialR_polarR u hr
  funext i
  rw [Vfield_apply, coords_smul, projTangent_single_apply, polarR_smul_apply, polarR_smul_apply, hR]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  split_ifs <;> ring

/-! ## 2. The angular lift -/

/-- `angularLift j v`: every scalar slot replaced by its differential applied to `V_j`. -/
noncomputable def angularLift (j : Fin 3) (v : SliceCorrection) : SliceCorrection :=
  (fun z c l => fderiv ℝ (fun y : SpatialPoint => v.1 y c l) z (Vfield j z),
   fun z c l => fderiv ℝ (fun y : SpatialPoint => v.2 y c l) z (Vfield j z))

/-- **The frozen slot identity.** -/
@[simp] theorem sliceCoefficient_angularLift (j : Fin 3) (v : SliceCorrection)
    (z : SpatialPoint) (s : Slot) :
    sliceCoefficient (angularLift j v) z s = fderiv ℝ (slotFun v s) z (Vfield j z) := by
  by_cases ha : s.1 = 0
  · have hs : slotFun v s = fun y : SpatialPoint => v.1 y s.2.1 s.2.2 := by
      funext y; simp [slotFun, sliceCoefficient, ha]
    rw [hs]
    simp [sliceCoefficient, angularLift, ha]
  · have hs : slotFun v s = fun y : SpatialPoint => v.2 y s.2.1 s.2.2 := by
      funext y; simp [slotFun, sliceCoefficient, ha]
    rw [hs]
    simp [sliceCoefficient, angularLift, ha]

theorem slotFun_angularLift (j : Fin 3) (v : SliceCorrection) (a : Slot) (z : SpatialPoint) :
    slotFun (angularLift j v) a z = fderiv ℝ (slotFun v a) z (Vfield j z) := by
  rw [slotFun_apply, sliceCoefficient_angularLift]

/-- **The planned sampling identity.** -/
theorem slotFun_angularLift_polarR (j : Fin 3) (v : SliceCorrection) (a : Slot)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    slotFun (angularLift j v) a (polarR r u) = angularDeriv (slotFun v a) u r j := by
  rw [slotFun_angularLift, Vfield_polarR j hr u, angularDeriv]

end KWAngularLift033

end

#print axioms KWAngularLift033.Vfield_polarR
#print axioms KWAngularLift033.sliceCoefficient_angularLift
#print axioms KWAngularLift033.slotFun_angularLift_polarR
