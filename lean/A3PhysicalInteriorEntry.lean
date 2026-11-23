import A3PhysicalLocalSmallness
import A3PhysicalTestEquation

noncomputable section
namespace KWA3PhysicalInteriorEntry
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports KWMinimumTarget
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3PhysicalWeakRows KWA3WeakProduct
open KWA3PhysicalLocalL4 KWA3PhysicalLocalSmallness KWA3PhysicalTestEquation
open KWA3NonlinearSetup KWA3GraphContraction KWA3ApproximationSmooth KWA3CoreIBP
open MeasureTheory Set Filter Metric
open scoped ENNReal

/-- The concrete analytic entry data now proved for the physical weak
correction. No smoothness or boundary conclusion about that correction
is a clause; no REG predicate occurs in this definition. -/
def InteriorEntry (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) : Prop :=
  SmoothCorrection (approximation d s) ∧
  HasWeakDerivatives (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) ∧
  (∀ K : Set Point, IsCompact K →
    MemLp (correctionValue (physicalField d s nu X)) 4 (halfSpaceMeasure.restrict K)) ∧
  (∀ K : Set Point, IsCompact K → ∀ i a,
    MemLp (fun p => physicalWeakDerivative d s nu hnu X p i a) 2
      (halfSpaceMeasure.restrict K)) ∧
  (∀ p ∈ halfSpace, ∀ eta : ℝ≥0∞, 0 < eta → ∃ r : ℝ, 0 < r ∧
    ball p r ⊆ halfSpace ∧ eLpNorm (correctionValue (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict (ball p r)) < eta) ∧
  (∀ f : Point → ℝ, scalarTest f → ∀ row : Fin 8, ∀ k : Fin 3,
    Integrable (fun p => f p * componentRows (approximation d s)
      (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p row k) halfSpaceMeasure ∧
    (∫ p, f p * componentRows (approximation d s)
      (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p row k
      ∂halfSpaceMeasure) = 0)

theorem graph_equation_interior_entry
    {d : Data} {hs : ScalarSmooth d} {s : Amplitude} {nu K Cf Ci : ℝ}
    (P : RealizedData d hs s nu K Cf Ci) (hg : ValidGeometry d s)
    (hnu : 0 ≤ nu) (hB : SmoothCorrection (approximation d s))
    (X : EnergyCarrier nu) (hX : GraphEquation P X) : InteriorEntry d s nu hnu X :=
  ⟨hB,physicalField_weak_derivatives d s hg nu hnu X,
    fun K hK => physicalField_local_memLp d s hg nu hnu X K hK,
    fun K hK i a => physical_derivative_local_memLp d s hg nu hnu X K hK i a,
    fun p hp eta heta => exists_small_interior_ball d s hg nu hnu X p hp eta heta,
    fun f hf row k => graph_equation_test_rows P hg hnu hB X hX f hf row k⟩

/-- At one radius derived from the actual data, the conditional contraction
supplies every entry clause. Its inverse and numeric contraction conditions
are visible; the regularity theorem itself is not proved by this consumer. -/
theorem small_conditional_interior_entry (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu K Cf Ci : ℝ, ∀ _P : RealizedData d hs s nu K Cf Ci,
      ∀ hnu : 0 ≤ nu, 0 ≤ Ci → 0 ≤ K → ∀ r : ℝ, 0 < r →
      (2*Ci)*K*r ≤ 1/4 → (2*Ci)*(Cf*amplitudeSize s) ≤ r/2 →
      ∃ X : EnergyCarrier nu, ‖X‖ ≤ r ∧ ‖X‖ ≤ (4*Ci*Cf)*amplitudeSize s ∧
        InteriorEntry d s nu hnu X := by
  obtain ⟨rho,hrho,h⟩ := small_geometry_and_approximation_smooth d hd hs
  refine ⟨rho,hrho,?_⟩
  intro s hs' nu K Cf Ci P hnu hCi hK r hr hsmall hforcing
  obtain ⟨hg,hB⟩ := h s hs'
  obtain ⟨X,hball,hbound,hgraph,_⟩ := graph_solution P hCi hK r hr hsmall hforcing
  exact ⟨X,hball,hbound,graph_equation_interior_entry P hg hnu hB X hgraph⟩

end KWA3PhysicalInteriorEntry
