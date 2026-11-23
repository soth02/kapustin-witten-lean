/-
Packet 038, final parent assembly: the actual fiber bound with ONE open hypothesis.

`FiniteSixth038.sixth_of_lowerBound` takes two hypotheses.  Lane C (`FiniteStructure038`)
discharges the first of them — `‖B n z‖² = (1 − n₂²) ‖M n z‖²` — from the accepted algebra
(`A² = −(1−n₂²)`, `A M = −M A`), with no new assumption.  This file performs that discharge,
so exactly ONE hypothesis remains open in the whole packet:

    hLow : ∀ z, muMinus (n 2) * ‖z‖² ≤ ‖M n z‖²          (`M n` bounded below by √μ₋)

That is a statement about the SINGLE symmetric operator `M n`, which the pinned Mathlib spectral
API can address; it is NOT the target, NOT a PSD predicate about `B`, and NOT a restatement of
the desired inequality.  `probes/MutationControl038.lean` proves it is also not removable.
-/
import FiniteSixth038
import FiniteStructure038

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFinite038

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical
open KWStruct038C

/-- The parent's `Bop` and lane C's `B` are the same actual composite, definitionally. -/
theorem Bop_eq_structB (n : E3) (z : ValueVec) : Bop n z = KWStruct038C.B n z := rfl

/-- **Lane C discharges the first ingredient.** -/
theorem Bop_norm_sq (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    ‖Bop n z‖ ^ 2 = sPar n * ‖M n z‖ ^ 2 := by
  rw [Bop_eq_structB, KWStruct038C.norm_B_sq n hn z, sPar_eq n hn]

/-- **The packet's strongest actual-fiber statement.**

For every unit `n` and every `z : ValueVec`, the one-sixth bound holds as soon as the single
symmetric operator `M n` is bounded below by `√(μ₋)`, with `μ₋ = ((√(9−8n₂²) − 1)/2)²`.
Every other ingredient — `A` skew, `M` self-adjoint, `A M = −M A`, `A² = −(1−n₂²)`,
`‖B z‖² = (1−n₂²)‖M z‖²`, Cauchy–Schwarz and the half-line scalar certificate — is proved.

This is an INTERMEDIATE lemma of packet 038, not its capstone. -/
theorem sixth_of_spectralLowerBound (n : E3) (hn : ‖n‖ = 1)
    (hLow : ∀ z : ValueVec, muMinus (n 2) * ‖z‖ ^ 2 ≤ ‖M n z‖ ^ 2) :
    ∀ z : ValueVec, 0 ≤ Qfib n z + n 2 ^ 2 / 6 * ‖z‖ ^ 2 :=
  sixth_of_lowerBound n hn (fun z => Bop_norm_sq n hn z) hLow

/-- The same statement in the form the plan's primary target is written in. -/
theorem sixthTarget_of_spectralLowerBound
    (hLow : ∀ n : E3, ‖n‖ = 1 → ∀ z : ValueVec, muMinus (n 2) * ‖z‖ ^ 2 ≤ ‖M n z‖ ^ 2) :
    SixthTarget := by
  intro n hn z
  exact sixth_of_spectralLowerBound n hn (hLow n hn) z

end KWFinite038
