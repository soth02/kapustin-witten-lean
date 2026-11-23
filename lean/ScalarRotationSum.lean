import ScalarIBP032Interface

/-! # Packet 032 — the tangential reconstruction `∑ₖ nₖ L_kj F = D_j F`

This is the parent-owned **first-gate** module.  It proves, from the *actual* sphere equation and
the *accepted* review-024 tangency of the derivative slots, the finite sum identity

    ∑ k, (u) k * rot k j F u r = angularDeriv F u r j        (`sum_coord_mul_rot`)

for `F = slotFun v a` the scalar carried by slot `a` of an actual `SliceCore` correction `v`.

The scalar tangency `∑ k, (u) k * angularDeriv (slotFun v a) u r k = 0` is **derived**, not
assumed: the accepted `KWReverseCore.sum_coord_mul_derivPart_eq_zero` is a statement about the
24-slot derivative vector, and review-030's `derivPart_slotEmbed` collapses that vector onto a
single scalar slot.  Tangency alone is not the reconstruction; the finite sum equality is.

No integration by parts, no integral, no new axiom. -/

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

/-- A fixed auxiliary slot used only to transport the accepted slot-vector tangency. -/
noncomputable def auxSlot : Slot := ((0 : Fin 2), (0 : Fin 4), (0 : Fin 3))

/-- **Scalar tangency.**  Derived from the accepted 24-slot statement through `slotEmbed`. -/
theorem sum_coord_mul_angularDeriv_eq_zero {v : SliceCorrection} (hv : SliceCore v) (a : Slot)
    (r : ℝ) (u : sphere (0 : E3) 1) :
    ∑ k : Fin 3, (u : E3) k * angularDeriv (slotFun v a) u r k = 0 := by
  have h := KWReverseCore.sum_coord_mul_derivPart_eq_zero
    (slotEmbed_core hv a auxSlot) r u auxSlot
  have hd : ∀ k : Fin 3, derivPart (angularOutput (slotEmbed a auxSlot v) r u) k auxSlot
      = angularDeriv (slotFun v a) u r k := by
    intro k; rw [derivPart_slotEmbed]; simp
  simpa only [hd] using h

/-- **First gate (G2).**  `∑ₖ nₖ L_kj F = D_j F`: the rotations reconstruct the full tangential
derivative.  The two inputs are the sphere equation `∑ nₖ² = 1` and the scalar tangency above. -/
theorem sum_coord_mul_rot {v : SliceCorrection} (hv : SliceCore v) (a : Slot) (j : Fin 3)
    (r : ℝ) (u : sphere (0 : E3) 1) :
    ∑ k : Fin 3, (u : E3) k * rot k j (slotFun v a) u r = angularDeriv (slotFun v a) u r j := by
  have hs := sphere_sq_sum u
  have ht := sum_coord_mul_angularDeriv_eq_zero hv a r u
  simp only [rot]
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hs ht
  linear_combination (angularDeriv (slotFun v a) u r j) * hs - ((u : E3) j) * ht

end KWScalarIBP032

end

#print axioms KWScalarIBP032.sum_coord_mul_angularDeriv_eq_zero
#print axioms KWScalarIBP032.sum_coord_mul_rot
