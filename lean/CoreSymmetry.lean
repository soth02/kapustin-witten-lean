import CoreFiberPairing

/-! # Packet 021: literal core symmetry of `J`/`B` at actual core points

Parent assembly.  The accepted 016 reductions `coreInner_reduction` / `coreInner_reduction_swap` rewrite both
core inner products as `σplus` integrals of the frozen `bFiber` against actual value outputs; Helper A's
`core_bFiber_pairing` (this packet, `CoreFiberPairing.lean`) identifies those two integrals.  Nothing here
assumes symmetry; the retained private seam `reduced_core_identity` is the single orientation step. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularCoreSymmetry

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- The reduced identity in the orientation produced by the accepted 016 reductions. -/
private theorem reduced_core_identity {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u : sphere (0 : E3) 1,
        ⟪valueOutput v r u, bFiber (u : E3) (valueOutput w s u) (angularOutput w s u)⟫_ℝ ∂σplus)
      = ∫ u : sphere (0 : E3) 1,
          ⟪bFiber (u : E3) (valueOutput v r u) (angularOutput v r u), valueOutput w s u⟫_ℝ ∂σplus :=
  (core_bFiber_pairing hv hw hr hs).symm

/-- **Core symmetry** at actual core points, independent fields and independent positive radii. -/
theorem core_symmetricPair {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ⟪J (corePoint hv hr), B (corePoint hw hs)⟫_ℝ = ⟪B (corePoint hv hr), J (corePoint hw hs)⟫_ℝ := by
  rw [coreInner_reduction hv hw hr hs, coreInner_reduction_swap hv hw hr hs]
  exact reduced_core_identity hv hw hr hs

/-- The frozen proposition, now supplied (discharges Helper B's hypothesis). -/
theorem coreSymmetric : CoreSymmetric := by
  intro v w hv hw r s hr hs
  exact core_symmetricPair hv hw hr hs

end KWAngularCoreSymmetry

#print axioms KWAngularCoreSymmetry.core_symmetricPair
#print axioms KWAngularCoreSymmetry.coreSymmetric
