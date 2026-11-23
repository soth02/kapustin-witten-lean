/-
Packet 041, part 12: the bounded parent assembly.

`singularDerivative_of_collarBound` combines

* the accepted energy identity `KWSingular037.singular_energy_identity : ES = ET + EM + EC`,
* the accepted principal estimate `KWPrincipal034.principal_estimate : 1/2 · Egrad ≤ ET + 9/2 · E0`,
* this packet's part-6 integral bound `KWIntegrated041.integratedSixth041 : -(E0/6) ≤ EM`,
* and the part-8 collar bound `-(18 · Ecollar) ≤ EC`,

into the singular derivative estimate `1/2 · Egrad ≤ ES + 14/3 · E0 + 18 · Ecollar`, with
`9/2 + 1/6 = 14/3`.

The collar bound enters as an explicit hypothesis here and is discharged unconditionally in
`SingularDerivativeFinal041` once the packet's own `cBound041` and `collarBound_of_cBound041`
are available.  Nothing about spectra, positivity, the full operator `R`, an inverse, or KW
existence is claimed.
-/
import IntegratedSixth041
import PrincipalEstimate

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWDerivative041

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037 KWFinite038
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **Part 12, conditional form.**  Only the collar estimate is assumed; every other input is an
accepted theorem or this packet's compiled part 6. -/
theorem singularDerivative_of_collarBound
    (hcollar : ∀ {v : SliceCorrection}, SliceCore v → ∀ {r : ℝ}, 0 < r →
      -(18 * KWReverseCore.Ecollar v r) ≤ KWSingular035.EC v r)
    {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (1/2 : ℝ) * KWReverseCore.Egrad v r
      ≤ KWSingular035.ES v r + (14/3 : ℝ) * KWReverseCore.E0 v r
          + 18 * KWReverseCore.Ecollar v r := by
  have hid : KWSingular035.ES v r
      = KWPrincipal034.ET v r + KWSingular035.EM v r + KWSingular035.EC v r :=
    KWSingular037.singular_energy_identity hv hr
  have hprin : (1/2 : ℝ) * KWReverseCore.Egrad v r
      ≤ KWPrincipal034.ET v r + (9/2 : ℝ) * KWReverseCore.E0 v r :=
    KWPrincipal034.principal_estimate hv hr
  have hEM : -(KWReverseCore.E0 v r / 6) ≤ KWSingular035.EM v r :=
    KWIntegrated041.integratedSixth041 hv hr
  have hEC : -(18 * KWReverseCore.Ecollar v r) ≤ KWSingular035.EC v r := hcollar hv hr
  linarith

end KWDerivative041

#print axioms KWDerivative041.singularDerivative_of_collarBound
