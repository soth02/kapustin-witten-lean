import ReverseCoreAssembly
import ReverseGraphExtension
import CollarCauchyLemma

/-! # Packet 023: conditional assembly to the frozen consumer

**Conditional.**  With the compiled slot bridge, the compiled Cauchy step (`collarCauchy_actual`), the scalar absorption and
the graph extension, the frozen consumer `∃ CZ, 0 ≤ CZ ∧ AngularGraphBound A J B CZ` follows from exactly **two** remaining
explicit open suppliers on actual core fields: `DerivativeLowerBound c C0 C1` (with `c > 0`, `C0, C1 ≥ 0`) and
`HardyBound H` (with `H ≥ 0`).  Neither is proved, assumed as an axiom, or hidden.  This does not supply the core estimate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Conditional core bound with the Cauchy step discharged. -/
theorem coreReverseBound_of_two_inputs {c C0 C1 H : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hH : 0 ≤ H)
    (h1 : DerivativeLowerBound c C0 C1) (h2 : HardyBound H) :
    CoreReverseBound (absorbConst c C0 C1 H) :=
  coreReverseBound_of_inputs hc hC0 hC1 hH h1 h2 collarCauchy_actual

/-- **Conditional graph bound** on the actual completed graph `G`, two visible suppliers. -/
theorem angularGraphBound_of_two_inputs {c C0 C1 H : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hH : 0 ≤ H)
    (h1 : DerivativeLowerBound c C0 C1) (h2 : HardyBound H) :
    AngularGraphBound A J B (absorbConst c C0 C1 H) :=
  angularGraphBound_of_core (coreReverseBound_of_two_inputs hc hC0 hC1 hH h1 h2)

/-- The frozen consumer statement, conditional on the same two suppliers. -/
theorem exists_angularGraphBound_of_two_inputs {c C0 C1 H : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hH : 0 ≤ H)
    (h1 : DerivativeLowerBound c C0 C1) (h2 : HardyBound H) :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ AngularGraphBound A J B CZ :=
  ⟨_, absorbConst_nonneg hc hH, angularGraphBound_of_two_inputs hc hC0 hC1 hH h1 h2⟩

end KWReverseCore

#print axioms KWReverseCore.angularGraphBound_of_two_inputs
#print axioms KWReverseCore.exists_angularGraphBound_of_two_inputs
