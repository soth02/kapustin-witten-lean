import A3EuclideanPhysicalL4
import A3PhysicalCoefficientData

noncomputable section
namespace KWA3EuclideanInteriorEntry
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports KWMinimumTarget
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3PhysicalWeakRows KWA3WeakProduct
open KWA3PhysicalInteriorEntry KWA3EuclideanCoordinates KWA3EuclideanPhysicalL4
open KWA3ConstantPrincipalRows KWA3PhysicalCoefficientData KWA3CoreIBP
open KWA3NonlinearSetup KWA3GraphContraction KWA3ApproximationSmooth
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff

/-- Concrete Euclidean inputs to the written critical local lemma. No smooth
representative, inverse, boundary assertion or regularity conclusion is a clause. -/
def EuclideanEntry (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) : Prop :=
  HasWeakDerivatives (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) ∧
  (∀ K : Set Point, IsCompact K → ∀ i a,
    MemLp (fun p => physicalWeakDerivative d s nu hnu X p i a) 2
      (halfSpaceMeasure.restrict K)) ∧
  (∀ K : Set Point, IsCompact K →
    MemLp (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict K)) ∧
  (∀ p ∈ halfSpace, ∀ eta : ℝ≥0∞, 0 < eta → ∃ r : ℝ, 0 < r ∧
    euclideanBall p r ⊆ halfSpace ∧
    eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict (euclideanBall p r)) < eta) ∧
  ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalCoefficient (approximation d s)) halfSpace ∧
  ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalForcing (approximation d s)) halfSpace ∧
  (∀ f : Point → ℝ, scalarTest f → ∀ row : Fin 8, ∀ k : Fin 3,
    Integrable (fun p => f p * constantPrincipalExpression (approximation d s)
      (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p row k) halfSpaceMeasure ∧
    (∫ p, f p * constantPrincipalExpression (approximation d s)
      (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p row k
      ∂halfSpaceMeasure) = 0)

/-- Assembly retains exactly the existing weak slots and actual coefficients. -/
theorem euclidean_entry_of_interior_entry (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (hX : InteriorEntry d s nu hnu X)
    (hV : ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalCoefficient (approximation d s)) halfSpace)
    (he : ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalForcing (approximation d s)) halfSpace) :
    EuclideanEntry d s nu hnu X :=
  ⟨hX.2.1, hX.2.2.2.1,
    fun K hK => physical_euclidean_local_memLp d s hg nu hnu X K hK,
    fun p hp eta heta => exists_small_euclidean_interior_ball d s hg nu hnu X p hp eta heta,
    hV, he, fun f hf row k => interior_entry_constant_principal_tests d s nu hnu X hX f hf row k⟩

/-- One radius derived before the amplitudes and carrier yields all Euclidean
entry data from the actual contraction. The existing RealizedData still exposes
its inverse; no classical elliptic bootstrap is asserted by this theorem. -/
theorem small_conditional_euclidean_entry (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu K Cf Ci : ℝ, ∀ _P : RealizedData d hs s nu K Cf Ci,
      ∀ hnu : 0 ≤ nu, 0 ≤ Ci → 0 ≤ K → ∀ r : ℝ, 0 < r →
      (2*Ci)*K*r ≤ 1/4 → (2*Ci)*(Cf*amplitudeSize s) ≤ r/2 →
      ∃ X : EnergyCarrier nu, ‖X‖ ≤ r ∧ ‖X‖ ≤ (4*Ci*Cf)*amplitudeSize s ∧
        EuclideanEntry d s nu hnu X := by
  obtain ⟨rg,hrg,hg⟩ := small_geometry_and_approximation_smooth d hd hs
  obtain ⟨rc,hrc,hc⟩ := small_actual_coefficient_source_smooth d hd hs
  refine ⟨min rg rc,lt_min hrg hrc,?_⟩
  intro s hs' nu K Cf Ci P hnu hCi hK r hr hsmall hforcing
  obtain ⟨hgeo,hB⟩ := hg s (hs'.trans_le (min_le_left _ _))
  obtain ⟨hV,he⟩ := hc s (hs'.trans_le (min_le_right _ _))
  obtain ⟨X,hball,hbound,hgraph,_⟩ := graph_solution P hCi hK r hr hsmall hforcing
  have hentry := graph_equation_interior_entry P hgeo hnu hB X hgraph
  exact ⟨X,hball,hbound,euclidean_entry_of_interior_entry d s hgeo nu hnu X hentry hV he⟩

end KWA3EuclideanInteriorEntry
