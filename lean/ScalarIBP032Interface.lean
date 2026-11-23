import ScalarRotationPairing

/-! # Packet 032 — frozen interface for the scalar tangential integration by parts

Slot 6 of `angular-027-036`; plan `work/auto-kw-angular-review-031/NEXT-PLAN.md`.

This module freezes **only names and signatures** used by the two helper lanes and by the parent
assembly.  It defines the general rotation field

    rot k j F u r  =  (u) k * angularDeriv F u r j  -  (u) j * angularDeriv F u r k

(`L_kj F = n_k D_j F - n_j D_k F`) and the normalized coordinate function `ncoord k`.
`rot_zero_one` records that the accepted review-030 `rot01` is literally `rot 0 1`, so the
accepted `rotation_skew_pairing` is the `(0,1)` instance of the general statement.

It assumes **no** integration-by-parts identity, no integrability statement and no new axiom. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWScalarIBP032

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The general angular rotation field -/

/-- `rot k j F u r = n_k D_j F - n_j D_k F`, with `n = (u : E3)` and `D = angularDeriv`
(the sampling radius `r` is already inside `angularDeriv`). -/
noncomputable def rot (k j : Fin 3) (F : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) (r : ℝ) : ℝ :=
  (u : E3) k * angularDeriv F u r j - (u : E3) j * angularDeriv F u r k

/-- **Bridge to the accepted review-030 object**: `rot01` is literally `rot 0 1`. -/
@[simp] theorem rot_zero_one (F : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) (r : ℝ) :
    rot 0 1 F u r = KWScalarIBP.rot01 F u r := rfl

/-- Antisymmetry in the index pair. -/
theorem rot_antisymm (k j : Fin 3) (F : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) (r : ℝ) :
    rot k j F u r = -rot j k F u r := by
  simp only [rot]; ring

/-- Diagonal rotations vanish. -/
@[simp] theorem rot_self (j : Fin 3) (F : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) (r : ℝ) :
    rot j j F u r = 0 := by
  simp only [rot]; ring

/-! ## 2. The normalized coordinate function -/

/-- `ncoord k z = z k / spatialR z`.  On the ray `polarR r u` with `0 < r` this is `(u : E3) k`. -/
noncomputable def ncoord (k : Fin 3) : SpatialPoint → ℝ := fun z => z k / spatialR z

@[simp] theorem ncoord_apply (k : Fin 3) (z : SpatialPoint) :
    ncoord k z = z k / spatialR z := rfl

/-- `coordMul k v` carries `ncoord k` into every slot: the frozen link to review-030's `coordMul`. -/
theorem slotFun_coordMul (k : Fin 3) (v : SliceCorrection) (a : Slot) (z : SpatialPoint) :
    slotFun (coordMul k v) a z = ncoord k z * slotFun v a z := by
  simp only [slotFun_apply, sliceCoefficient_coordMul, ncoord_apply]

end KWScalarIBP032

end

#print axioms KWScalarIBP032.rot_zero_one
#print axioms KWScalarIBP032.rot_antisymm
#print axioms KWScalarIBP032.slotFun_coordMul
