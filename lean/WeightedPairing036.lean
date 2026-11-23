/-
Packet 036 lane A, step 2: the **unconditional** weighted scalar tangential pairing.

`KWSingular035W.weighted_scalar_tangential_ibp_ae` retained four integrability side conditions
`hI1 … hI4`.  They are discharged in `WeightedIntegrability036` from core-field data alone, so the
pairing below keeps ONLY `SliceCore v`, `SliceCore w` and the two positive radii.
-/
import WeightedIntegrability036

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular036A2

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open KWSingular035A KWSingular035A2 KWSingular035W KWSingular036A
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **The weighted scalar tangential pairing, unconditional.**
`∫ (c/h)(D_j F · G + F · D_j G) = ∫ (c δ_{j2}/h² + (n_j c - D_j c)/h) F G`, retaining only the two
core-field hypotheses and the two positive radii. -/
theorem weighted_scalar_tangential_ibp_core {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u, cc c0 cX cY u / (u : E3) 2
        * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)
          + slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j) ∂σplus)
      = ∫ u, (cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * cc c0 cX cY u - Dcc c0 cX cY j u) / (u : E3) 2)
          * (slotFun v a (polarR r u) * slotFun w b (polarR s u)) ∂σplus :=
  KWSingular035W.weighted_scalar_tangential_ibp_ae hv hw c0 cX cY a b j hr hs
    (KWSingular036A.integrable_I1 hv hw c0 cX cY a b j hr hs)
    (KWSingular036A.integrable_I2 hv hw c0 cX cY a b j hr hs)
    (KWSingular036A.integrable_I3 hv hw c0 cX cY a b j hr hs)
    (KWSingular036A.integrable_I4 hv hw c0 cX cY a b j hr hs)

#print axioms weighted_scalar_tangential_ibp_core

end KWSingular036A2
