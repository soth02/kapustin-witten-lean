/-
Packet 042, part 13: the literal predicate `KWReverseCore.DerivativeLowerBound (1/8) (8/3) (9/2)`.

Arithmetic.  The accepted `KWFinal041.singularDerivative041` gives, on every actual core and
positive radius,
    (1/2)·Egrad ≤ ES + (14/3)·E0 + 18·Ecollar.
Part 11 (`fullEnergy042`) gives ES ≤ 4·EB + 6·E0.  Substituting and dividing by 4:
    (1/8)·Egrad ≤ EB + (6 + 14/3)/4 · E0 + (18/4)·Ecollar = EB + (8/3)·E0 + (9/2)·Ecollar,
since 14/12 + 3/2 = 7/6 + 9/6 = 8/3 and 18/4 = 9/2.  No hypothesis survives: both inputs are
theorems about every `SliceCore v` and every `r > 0`.
-/
import FullEnergy042

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFull042

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **Target 4 / part 13.** -/
theorem derivativeBound042 :
    KWReverseCore.DerivativeLowerBound (1/8 : ℝ) (8/3 : ℝ) (9/2 : ℝ) := by
  intro v hv r hr
  have h1 := KWFinal041.singularDerivative041 hv hr
  have h2 := fullEnergy042 hv hr
  linarith

end KWFull042

#print axioms KWFull042.derivativeBound042
