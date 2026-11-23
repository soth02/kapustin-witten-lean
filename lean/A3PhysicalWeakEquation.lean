import A3PhysicalWeakRows
import A3WeakLinearRows
import A3PhysicalNonlinear
import A3OutputZeroTransport
import A3NormalizedWeakEquation

noncomputable section
namespace KWA3PhysicalWeakEquation
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWAlignedAugmentedSource KWA1LocalRows KWA1JetCoefficients
open KWA3EnergyCarrier KWA3OutputL2 KWA3WeakValue KWA3PhysicalWeakField
open KWA3PhysicalWeakRows KWA3WeakLinearRows KWA3PhysicalNonlinear KWA3OutputZeroTransport
open KWA3NormalizedWeakEquation KWA3CompletedEquation KWA3NonlinearSetup KWA3GraphContraction
open KWA3WeakProduct MeasureTheory Set Filter

/-- Exact transport of the full normalized expression, retaining the actual
forcing and affine gauge and using the certified physical weak derivatives. -/
theorem physical_weak_transport (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    (fun p => weakExpression d s nu (valueField nu X) X.val p) =ᵐ[halfSpaceMeasure]
      (fun p => pack ((weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
        (physicalWeakRows (approximation d s) (physicalField d s nu X)
          (physicalWeakDerivative d s nu hnu X) (alignment d s p)))) := by
  filter_upwards [linear_physical_ae d s hg nu hnu X,
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hl hp
  unfold weakExpression
  rw [hl,valueField_quadratic_transport d s hg nu X p hp,forcing_transport]
  simp only [physicalWeakRows,map_add,smul_add,←packMap_apply]
  rfl

theorem normalized_zero_implies_physical_zero (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (hz : ∀ᵐ p ∂halfSpaceMeasure, weakExpression d s nu (valueField nu X) X.val p = 0) :
    ∀ᵐ p ∂halfSpaceMeasure,
      physicalWeakRows (approximation d s) (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X) p = 0 := by
  apply weighted_output_zero_ae d s hg nu
  filter_upwards [physical_weak_transport d s hg nu hnu X,hz] with p ht hp
  rw [hp] at ht
  ext r k
  exact (congrArg (fun z : OutputValue => z (r,k)) ht).symm

/-- An actual completed graph equation yields all seven physical weak KW
rows and the physical affine gauge. The inverse inside RealizedData remains
an input; this theorem does not create it or assert smoothness of the field. -/
theorem graph_equation_physical_rows
    {d : Data} {hs : ScalarSmooth d} {s : Amplitude} {nu K Cf Ci : ℝ}
    (P : RealizedData d hs s nu K Cf Ci) (hg : ValidGeometry d s)
    (hnu : 0 ≤ nu) (X : EnergyCarrier nu) (hX : GraphEquation P X) :
    HasWeakDerivatives (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) ∧
      (∀ᵐ p ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3,
        componentRows (approximation d s) (physicalField d s nu X)
          (physicalWeakDerivative d s nu hnu X) p r k = 0) := by
  refine ⟨physicalField_weak_derivatives d s hg nu hnu X,?_⟩
  have hz : ∀ᵐ p ∂halfSpaceMeasure, weakExpression d s nu (valueField nu X) X.val p = 0 := by
    filter_upwards [graph_equation_all_rows P hg X hX] with p hp
    ext idx
    exact hp idx.1 idx.2
  filter_upwards [normalized_zero_implies_physical_zero d s hg nu hnu X hz] with p hp
  rw [physicalWeakRows_components] at hp
  intro r k
  exact congrFun (congrFun hp r) k

/-- Conditional contraction has an actual physical weak-row consumer.
Its explicit inverse/bounds and smallness hypotheses remain unchanged.
Smoothness of the approximation is supplied separately from valid data
when interpreting these rows as the physical weak correction problem. -/
theorem contraction_physical_rows
    {d : Data} {hs : ScalarSmooth d} {s : Amplitude} {nu K Cf Ci : ℝ}
    (P : RealizedData d hs s nu K Cf Ci) (hg : ValidGeometry d s)
    (hnu : 0 ≤ nu) (hCi : 0 ≤ Ci) (hK : 0 ≤ K) (r : ℝ) (hr : 0 < r)
    (hsmall : (2*Ci)*K*r ≤ 1/4) (hforcing : (2*Ci)*(Cf*amplitudeSize s) ≤ r/2) :
    ∃ X : EnergyCarrier nu, ‖X‖ ≤ r ∧ ‖X‖ ≤ (4*Ci*Cf)*amplitudeSize s ∧
      HasWeakDerivatives (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) ∧
      (∀ᵐ p ∂halfSpaceMeasure, ∀ row : Fin 8, ∀ k : Fin 3,
        componentRows (approximation d s) (physicalField d s nu X)
          (physicalWeakDerivative d s nu hnu X) p row k = 0) := by
  obtain ⟨X,hball,hbound,hgraph,_⟩ := graph_solution P hCi hK r hr hsmall hforcing
  exact ⟨X,hball,hbound,graph_equation_physical_rows P hg hnu X hgraph⟩

end KWA3PhysicalWeakEquation
