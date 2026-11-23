/-
Packet 042, parts 14–15: the **actual angular graph bound**, with a uniform nonnegative constant.

`KWReverseCore.exists_angularGraphBound_of_derivative_lower_bound` is the accepted review-028
consumer: it already carries the Hardy bound `HardyBound 4` and the collar Cauchy step internally,
so the only remaining premise is the derivative lower bound, supplied here by `derivativeBound042`.
The `A`, `J`, `B` are the accepted operators `KWAngularClosedGraph.A`, `KWAngularClosedGraph.J`,
`KWAngularOperator.B` — *not* the finite fiber operator `KWSingular035.A` of the singular estimate.
`CZ` is quantified outside the field and radius, as the accepted predicate demands.
-/
import DerivativeBound042
import HardyConsumer

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFull042

open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **Targets 14–15.**  No derivative-bound, Hardy, decomposition, norm, integrability or matrix
hypothesis survives. -/
theorem angularGraphBound042 :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ KWCRadialEstimate.AngularGraphBound
      KWAngularClosedGraph.A KWAngularClosedGraph.J KWAngularOperator.B CZ :=
  KWReverseCore.exists_angularGraphBound_of_derivative_lower_bound
    (by norm_num) (by norm_num) (by norm_num) derivativeBound042

end KWFull042

#print axioms KWFull042.angularGraphBound042
#check @KWFull042.angularGraphBound042
