import A3PhysicalWeakEquation
import A3ApproximationSmooth

noncomputable section
namespace KWA3PhysicalWeakConsumer
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3PhysicalWeakRows KWA3WeakProduct
open KWA3NonlinearSetup KWA3GraphContraction KWA3PhysicalWeakEquation
open KWA3ApproximationSmooth MeasureTheory

/-- A single geometric radius supplies a smooth actual background and the
conditional physical weak-row conclusion. The correction has proved weak
derivatives; it is not asserted smooth. The inverse remains inside P. -/
theorem small_conditional_physical_rows (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu K Cf Ci : ℝ, ∀ _P : RealizedData d hs s nu K Cf Ci,
      0 ≤ nu → 0 ≤ Ci → 0 ≤ K → ∀ r : ℝ, 0 < r →
      (2*Ci)*K*r ≤ 1/4 → (2*Ci)*(Cf*amplitudeSize s) ≤ r/2 →
      SmoothCorrection (approximation d s) ∧
      ∃ X : EnergyCarrier nu, ‖X‖ ≤ r ∧ ‖X‖ ≤ (4*Ci*Cf)*amplitudeSize s ∧
        ∃ dv : Point → Fin 4 → Slot → ℝ,
          HasWeakDerivatives (physicalField d s nu X) dv ∧
          (∀ᵐ p ∂halfSpaceMeasure, ∀ row : Fin 8, ∀ k : Fin 3,
            componentRows (approximation d s) (physicalField d s nu X) dv p row k = 0) := by
  obtain ⟨rho,hrho,h⟩ := small_geometry_and_approximation_smooth d hd hs
  refine ⟨rho,hrho,?_⟩
  intro s hs' nu K Cf Ci P hnu hCi hK r hr hsmall hforcing
  obtain ⟨hg,hsm⟩ := h s hs'
  obtain ⟨X,hball,hbound,hdv,hrows⟩ :=
    contraction_physical_rows P hg hnu hCi hK r hr hsmall hforcing
  exact ⟨hsm,X,hball,hbound,physicalWeakDerivative d s nu hnu X,hdv,hrows⟩

end KWA3PhysicalWeakConsumer
