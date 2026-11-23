import A3WeakDerivatives
import A3CompletedEquation

noncomputable section
namespace KWA3NormalizedWeakEquation
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3WeakValue KWA3WeakDerivatives
open KWA3StaticClosable KWA3CompletedDifference KWA2QuadraticCoefficients
open KWA3CompletedEquation KWA3NonlinearSetup KWA3GraphContraction
open MeasureTheory Set Filter

/-- The actual weighted coefficient expression, evaluated on a genuine
normalized field and its weak jets. It retains the approximation forcing. -/
def weakExpression (d : Data) (s : Amplitude) (nu : ℝ)
    (v : Correction) (J : JetL2) (p : Point) : OutputValue :=
  staticFiber d nu p (J p) + outputCoefficients d s nu p (J p) +
    pack (weightedCoefficient d s nu p (correctionValue v p)
      (correctionValue v p)) + pack (residual d nu s 0 p)

theorem valueField_expression (d : Data) (s : Amplitude) (nu : ℝ)
    (X : EnergyCarrier nu) :
    weakExpression d s nu (valueField nu X) X.val = completedExpression d s nu X := rfl

/-- Every solution of the actual completed graph equation has a genuine
normalized L4 field whose derivative slots are its distributional derivatives,
and the full weighted expression vanishes on one common full-measure set. -/
theorem graph_equation_has_normalized_weak_field
    {d : Data} {hs : ScalarSmooth d} {s : Amplitude} {nu K Cf Ci : ℝ}
    (P : RealizedData d hs s nu K Cf Ci) (hg : ValidGeometry d s)
    (X : EnergyCarrier nu) (hX : GraphEquation P X) :
    ∃ v : Correction, MemLp (correctionValue v) 4 halfSpaceMeasure ∧
      (∀ᵐ p ∂halfSpaceMeasure, ∀ a : Slot, coefficient v p a / p 3 = X.val p (0,a)) ∧
      HasWeakJets v X.val ∧
      (∀ᵐ p ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3,
        weakExpression d s nu v X.val p (r,k) = 0) := by
  refine ⟨valueField nu X,valueField_memLp nu X,valueField_hardy nu X,
    valueField_weak_jets nu X,?_⟩
  simpa only [valueField_expression] using graph_equation_all_rows P hg X hX

/-- The existing conditional contraction now yields a normalized weak
field, not merely a completed jet. The inverse inside P and its smallness
conditions are still inputs; no regularity or physical existence is proved. -/
theorem contraction_has_normalized_weak_field
    {d : Data} {hs : ScalarSmooth d} {s : Amplitude} {nu K Cf Ci : ℝ}
    (P : RealizedData d hs s nu K Cf Ci) (hg : ValidGeometry d s)
    (hCi : 0 ≤ Ci) (hK : 0 ≤ K) (r : ℝ) (hr : 0 < r)
    (hsmall : (2*Ci)*K*r ≤ 1/4)
    (hforcing : (2*Ci)*(Cf*amplitudeSize s) ≤ r/2) :
    ∃ X : EnergyCarrier nu, ‖X‖ ≤ r ∧ ‖X‖ ≤ (4*Ci*Cf)*amplitudeSize s ∧
      ∃ v : Correction, MemLp (correctionValue v) 4 halfSpaceMeasure ∧
        (∀ᵐ p ∂halfSpaceMeasure, ∀ a : Slot, coefficient v p a / p 3 = X.val p (0,a)) ∧
        HasWeakJets v X.val ∧
        (∀ᵐ p ∂halfSpaceMeasure, ∀ row : Fin 8, ∀ k : Fin 3,
          weakExpression d s nu v X.val p (row,k) = 0) := by
  obtain ⟨X,hball,hbound,hgraph,_⟩ := graph_solution P hCi hK r hr hsmall hforcing
  exact ⟨X,hball,hbound,graph_equation_has_normalized_weak_field P hg X hgraph⟩

end KWA3NormalizedWeakEquation
