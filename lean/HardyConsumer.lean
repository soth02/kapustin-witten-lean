import CoreHardyFinal
import PhysicalEstimateConditional

/-! # Packet 026 (parent): what `HardyBound 4` discharges downstream

`hardyBound_four` is now an unconditional theorem about every actual core field, so the accepted
review-023 consumer `exists_angularGraphBound_of_two_inputs` can be instantiated at `H = 4`.  This
module records **exactly** what that buys and what it does not.

It buys: the `HardyBound` hypothesis of the two-input consumer.
It does **not** buy: `DerivativeLowerBound c C0 C1` (still an explicit hypothesis, with `0 < c`,
`0 ≤ C0`, `0 ≤ C1` retained) or `AngularFormNonneg J B` (still an explicit hypothesis of the
physical estimate).  Symmetry is *not* a hypothesis here — `SymmetricPair J B` is the accepted
review-021 `KWAngularCoreSymmetry.actual_symmetricPair`, an unconditional theorem.

Nothing below is an unconditional graph bound, closed-graph statement, inverse, or KW existence
claim. -/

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

variable {v : SliceCorrection}

/-- **One supplier left for the graph bound.**  With Hardy discharged at `H = 4`, the accepted
two-input consumer needs only `DerivativeLowerBound c C0 C1`, with its constant side conditions
retained explicitly. -/
theorem exists_angularGraphBound_of_derivative_lower_bound
    {c C0 C1 : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (h1 : DerivativeLowerBound c C0 C1) :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ AngularGraphBound A J B CZ :=
  exists_angularGraphBound_of_two_inputs hc hC0 hC1 (by norm_num) h1 hardyBound_four

/-- **Physical corollary.**  Two explicit premises remain: angular-form positivity and the
derivative lower bound.  The symmetry premise of review-016 is discharged by the accepted
review-021 theorem, not assumed. -/
theorem physical_estimate_of_form_and_derivative_lower_bound
    (hform : AngularFormNonneg J B)
    {c C0 C1 : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (h1 : DerivativeLowerBound c C0 C1) :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ ∀ w : SliceCorrection, SliceCore w →
      (∫ z, KWA3SliceEnergy.spatialDensity w z ∂spatialMeasure)
        ≤ (1 + 8 * CZ) * ∫ z, ‖origOutput w z‖ ^ 2 ∂spatialMeasure :=
  KWAngularOperator.physical_estimate_of_premises
    KWAngularCoreSymmetry.actual_symmetricPair hform
    (exists_angularGraphBound_of_derivative_lower_bound hc hC0 hC1 h1)

end KWReverseCore

#print axioms KWReverseCore.exists_angularGraphBound_of_derivative_lower_bound
#print axioms KWReverseCore.physical_estimate_of_form_and_derivative_lower_bound
#check @KWReverseCore.exists_angularGraphBound_of_derivative_lower_bound
#check @KWReverseCore.physical_estimate_of_form_and_derivative_lower_bound
