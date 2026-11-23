import OperatorEnergyTransport
import OutputNormalization

/-! # Packet 015: the original component-output energy (parent integration of consumers A and B)

Consumer B (`OutputNormalization.lean`, helper A, checked and copied by the parent) constructs the original static
component rows `origOutput v z : EuclideanSpace ℝ (Fin 8 × Fin 3)` independently from the source rows
(`q01,q02,q03,q12,q13,q23,g,S`, each with three Lie components) and proves `origOutput v z = p0Map (physOperator v z)`
for the explicit constant signed-permutation output map `p0Map`, with `‖p0Map x‖ = ‖x‖`.  Combined with consumer A
(`coneEnergy_eq_physical_energy`), the weighted cone energy on the accepted joint curve is the carrier integral of the
squared original output.  The accepted left-hand bridge `jointCurve_energy_bridge` is restated on the same curve.

This supplies the operator identification, not the estimate: `SymmetricPair`, `AngularFormNonneg`,
`AngularGraphBound` and the nonnegative graph constant remain open. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWPhysPolar
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission
open KWCConeTransport KWCConeEnergy

variable {v : SliceCorrection}

theorem measurable_origOutput_sq (hv : SliceCore v) : Measurable (fun z => ‖origOutput v z‖ ^ 2) := by
  simp only [norm_origOutput_sq]
  exact measurable_physOperator_sq hv

/-- Real integrability of the original output density on the carrier. -/
theorem origOutput_sq_integrable (hv : SliceCore v) :
    Integrable (fun z => ‖origOutput v z‖ ^ 2) spatialMeasure := by
  simp only [norm_origOutput_sq]
  exact physOperator_sq_integrable hv

/-- The original and normalized output energies agree pointwise, hence as carrier integrals (no core needed). -/
theorem origEnergy_eq_physical_energy (v : SliceCorrection) :
    ∫ z, ‖origOutput v z‖ ^ 2 ∂spatialMeasure = ∫ z, ‖physOperator v z‖ ^ 2 ∂spatialMeasure := by
  simp only [norm_origOutput_sq]

/-- **Consumers A + B**: the weighted cone energy on the accepted joint curve is the carrier integral of the squared
original component output. -/
theorem origEnergy_eq_coneEnergy (hv : SliceCore v) :
    ∫ z, ‖origOutput v z‖ ^ 2 ∂spatialMeasure = ConeEnergy Gamma J B (jointCurve hv) := by
  rw [origEnergy_eq_physical_energy, coneEnergy_eq_physical_energy hv]

/-- **Operator identification card** on one curve: the accepted left-hand bridge, the normalized right-hand
transport, and the original-output transport.  Symmetry, form nonnegativity and the reverse graph bound are not here. -/
theorem operator_identification (hv : SliceCore v) :
    ((∫ z, spatialDensity v z ∂spatialMeasure) =
        ∫ r in Set.Ioi (0 : ℝ), (r ^ 2 * ‖J (deriv (jointCurve hv) r)‖ ^ 2 + ‖A (jointCurve hv r)‖ ^ 2))
    ∧ (ConeEnergy Gamma J B (jointCurve hv) = ∫ z, ‖physOperator v z‖ ^ 2 ∂spatialMeasure)
    ∧ (ConeEnergy Gamma J B (jointCurve hv) = ∫ z, ‖origOutput v z‖ ^ 2 ∂spatialMeasure) :=
  ⟨jointCurve_energy_bridge hv, coneEnergy_eq_physical_energy hv, (origEnergy_eq_coneEnergy hv).symm⟩

end KWAngularOperator

#print axioms KWAngularOperator.origOutput_sq_integrable
#print axioms KWAngularOperator.origEnergy_eq_coneEnergy
#print axioms KWAngularOperator.operator_identification
