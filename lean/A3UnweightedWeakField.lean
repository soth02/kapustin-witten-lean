import A3UnweightBounds
import A3WeakProduct
import A3NormalizedWeakEquation

noncomputable section
namespace KWA3UnweightedWeakField
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EnergyCarrier
open KWA3WeakValue KWA3WeakDerivatives KWA3UnweightBounds KWA3WeakProduct
open KWA1IntegralWeight MeasureTheory Set Filter

theorem unweightJet_hardy (nu : ℝ) (J : JetL2) (p : Point) (a : Slot) :
    unweightJet nu J p (0,a) = weight nu (p 3) * J p (0,a) := by
  simp [unweightJet,jetShear,heightShift_apply]

theorem unweightJet_derivative (nu : ℝ) (J : JetL2) (p : Point) (i : Fin 4) (a : Slot) :
    unweightJet nu J p (i.succ,a) = weight nu (p 3) *
      (J p (i.succ,a) + if i=3 then nu/(1+p 3)*J p (0,a) else 0) := by
  fin_cases i <;> simp [unweightJet,jetShear,heightShift_apply]

theorem unweighted_hardy (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ a : Slot,
      coefficient (unweightedField nu X) p a / p 3 = unweightedJetL2 nu hnu X.val p (0,a) := by
  filter_upwards [valueField_hardy nu X,unweightedJetL2_represents nu hnu X.val]
    with p hp he
  intro a
  rw [he,unweightJet_hardy]
  change coefficient (scalarMultiply (fun q => weight nu (q 3)) (valueField nu X)) p a / p 3 = _
  rw [coefficient_scalarMultiply,mul_div_assoc,hp a]

/-- Removing the weight produces an actual aligned L4 field whose complete
Hardy/weak-derivative jet is globally L2 for every nonnegative exponent. -/
theorem unweighted_weak_jets (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    HasWeakJets (unweightedField nu X) (unweightedJetL2 nu hnu X.val) := by
  apply hasWeakJets_of_ae_derivatives _ _ _
    (carrier_smooth_mul nu X (fun p => weight nu (p 3)) (height_weight_smooth nu))
  filter_upwards [valueField_hardy_mul nu X,unweightedJetL2_represents nu hnu X.val,
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hh he hp
  intro i a
  rw [he,unweightJet_derivative]
  exact weight_productDerivative nu _ X.val p hp hh i a

/-- This unweighting step has no scalar, PDE, inverse, or regularity import.
It does not assert a physical-coordinate weak equation or smoothness. -/
theorem carrier_has_unweighted_weak_field (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∃ u : Correction, ∃ J : JetL2,
      MemLp (correctionValue u) 4 halfSpaceMeasure ∧
      (∀ᵐ p ∂halfSpaceMeasure, ∀ a : Slot, coefficient u p a / p 3 = J p (0,a)) ∧
      HasWeakJets u J ∧ ‖J‖ ≤ (1+nu)*‖X.val‖ ∧
      EqOn (correctionValue (weightedCorrection nu u)) (correctionValue (valueField nu X)) halfSpace :=
  ⟨unweightedField nu X,unweightedJetL2 nu hnu X.val,
    unweighted_value_memLp nu hnu X,unweighted_hardy nu hnu X,
    unweighted_weak_jets nu hnu X,unweightedJetL2_norm nu hnu X.val,weight_inverse_on nu X⟩

/-- The actual graph solution now carries an unweighted aligned weak field.
The equation displayed here remains normalized: physical transport is not
smuggled into this consumer as a new hypothesis or an inferred equality. -/
theorem graph_solution_has_unweighted_field
    {d : KWTargetApproximation.Data} {hs : KWMinimumTarget.ScalarSmooth d}
    {s : KWTargetApproximation.Amplitude} {nu K Cf Ci : ℝ}
    (P : KWA3NonlinearSetup.RealizedData d hs s nu K Cf Ci)
    (hg : KWTargetApproximation.ValidGeometry d s) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) (hX : KWA3GraphContraction.GraphEquation P X) :
    HasWeakJets (unweightedField nu X) (unweightedJetL2 nu hnu X.val) ∧
      MemLp (correctionValue (unweightedField nu X)) 4 halfSpaceMeasure ∧
      (∀ᵐ p ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3,
        KWA3NormalizedWeakEquation.weakExpression d s nu (valueField nu X) X.val p (r,k) = 0) :=
  ⟨unweighted_weak_jets nu hnu X,unweighted_value_memLp nu hnu X,
    KWA3CompletedEquation.graph_equation_all_rows P hg X hX⟩

end KWA3UnweightedWeakField
