/-
PhysEnergy036 — PHYS-E-Lean.  Discharge the accepted conditional physical estimate
(043, `KWPositivity043.physical_estimate_of_coreEnergyNonneg`, PositivityInterface043.lean:87-91)
against the accepted premise-free core-energy constant (035, `KWCoreEnergy035.actual_core_energy035`).

Two accepted Lean suppliers only.  The written 111 composition fixes the statement and shape and is
not cited by the proof term.  No new mathematics: this is one function application.
The `open` block is the 043 block verbatim so that the conclusion is spelled exactly as 043:89-91.
-/
import PositivityInterface043
import CoreEnergy035

set_option autoImplicit false

namespace KWPhysEnergy036

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **PHYS-E-Lean.** The verbatim 043:89-91 charge-one physical estimate with no premise. -/
theorem actual_physical_estimate036 :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ ∀ w : SliceCorrection, SliceCore w →
      (∫ z, KWA3SliceEnergy.spatialDensity w z ∂spatialMeasure)
        ≤ (1 + 8 * CZ) * ∫ z, ‖origOutput w z‖ ^ 2 ∂spatialMeasure :=
  KWPositivity043.physical_estimate_of_coreEnergyNonneg KWCoreEnergy035.actual_core_energy035

end KWPhysEnergy036
