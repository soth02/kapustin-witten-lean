import OperatorEnergyOriginal

/-! # Packet 016: the conditional physical estimate on the accepted joint curve

The accepted identities of packets 012 and 015 place the physical derivative energy and the original operator-output
energy on one common core curve `jointCurve hv` in the completed graph `G`: the left-hand bridge
`jointCurve_energy_bridge` and the right-hand transport `origEnergy_eq_coneEnergy`.  The literal core consumer
`KWCConeEnergy.cone_core_estimate` therefore applies verbatim, **conditional on its three angular premises**
`SymmetricPair J B`, `AngularFormNonneg J B`, `AngularGraphBound A J B CZ` (with `0 ≤ CZ`), none of which is proved
here or anywhere in the accepted chain.  This module is an application certificate: it shows that supplying those
premises for the actual `J`, `A`, `B` on the actual `G` yields the physical estimate with the explicit factor
`1 + 8 * CZ`, and nothing more.  No premise is hidden in a new predicate; no premise is discharged. -/

noncomputable section
set_option maxHeartbeats 400000

namespace KWAngularOperator

open MeasureTheory Set
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWPhysPolar KWPhysConeEnergy
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission
open KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate KWCCoreSupport KWCConeTransport KWCConeEnergy

variable {v : SliceCorrection}

/-- Both sides of the target are real integrals of integrable functions (accepted theorems restated; no
totalization is used anywhere below). -/
theorem physical_estimate_sides_integrable (hv : SliceCore v) :
    Integrable (spatialDensity v) spatialMeasure ∧
      Integrable (fun z => ‖origOutput v z‖ ^ 2) spatialMeasure :=
  ⟨spatialDensity_integrable hv, origOutput_sq_integrable hv⟩

/-- **The conditional physical estimate (original output).**  Under the three unsupplied angular premises and
`0 ≤ CZ`, the physical derivative energy of a core correction is bounded by `(1 + 8 * CZ)` times the carrier
integral of its squared original operator output.  The proof is the composition of the accepted left-hand bridge, the
accepted right-hand transport and the literal core consumer on the same curve `jointCurve hv`. -/
theorem physical_estimate_conditional (hv : SliceCore v)
    (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    {CZ : ℝ} (hgraph : AngularGraphBound A J B CZ) (hCZ : 0 ≤ CZ) :
    (∫ z, spatialDensity v z ∂spatialMeasure)
      ≤ (1 + 8 * CZ) * ∫ z, ‖origOutput v z‖ ^ 2 ∂spatialMeasure := by
  rw [jointCurve_energy_bridge hv, origEnergy_eq_coneEnergy hv]
  exact cone_core_estimate hsym hform hgraph hCZ (jointCurve_coreField hv)

/-- The same estimate for the normalized operator output (same consumer, same curve; the two right-hand sides are
equal pointwise by `norm_origOutput_sq`). -/
theorem physical_estimate_conditional_normalized (hv : SliceCore v)
    (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    {CZ : ℝ} (hgraph : AngularGraphBound A J B CZ) (hCZ : 0 ≤ CZ) :
    (∫ z, spatialDensity v z ∂spatialMeasure)
      ≤ (1 + 8 * CZ) * ∫ z, ‖physOperator v z‖ ^ 2 ∂spatialMeasure := by
  rw [← origEnergy_eq_physical_energy v]
  exact physical_estimate_conditional hv hsym hform hgraph hCZ

/-- **Application boundary card.** The exact remaining obligations, as one conjunction of the literal predicates
that would discharge the estimate for every core correction.  This is a restatement of the hypotheses, not a claim
that any of them holds. -/
theorem physical_estimate_of_premises
    (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    (hgraph : ∃ CZ : ℝ, 0 ≤ CZ ∧ AngularGraphBound A J B CZ) :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ ∀ v : SliceCorrection, SliceCore v →
      (∫ z, spatialDensity v z ∂spatialMeasure)
        ≤ (1 + 8 * CZ) * ∫ z, ‖origOutput v z‖ ^ 2 ∂spatialMeasure := by
  obtain ⟨CZ, hCZ, hg⟩ := hgraph
  exact ⟨CZ, hCZ, fun v hv => physical_estimate_conditional hv hsym hform hg hCZ⟩

end KWAngularOperator

#print axioms KWAngularOperator.physical_estimate_sides_integrable
#print axioms KWAngularOperator.physical_estimate_conditional
#print axioms KWAngularOperator.physical_estimate_conditional_normalized
#print axioms KWAngularOperator.physical_estimate_of_premises
