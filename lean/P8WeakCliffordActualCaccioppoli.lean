import P8WeakCliffordCaccioppoli
import P8WeakCliffordIntegrability

/-! The nonlinear Caccioppoli estimate for the original completed-energy
representative. No smoothness or PDE is supplied for its core approximants. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWP8Truncation KWWeakClifford
open MeasureTheory Set
open scoped InnerProductSpace

/-- The actual finite-L weighted gradient estimate consumes only the
original geometry and Euclidean weak entry, with a compact interior cutoff. -/
theorem actual_p8_energy
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X)
    (eta : Point→ℝ) (heta : scalarTest eta) (L : ℝ) (hL : 0<L) :
    let U := fieldVector (physicalField d s nu X)
    let J := weakGradient (physicalWeakDerivative d s nu hnu X)
    let F := actualForce (approximation d s) (physicalField d s nu X)
    let mu := halfSpaceMeasure.restrict (tsupport eta)
    (∫p,eta p^2*theta L (U p)*(∑i : Fin 4,‖J p i‖^2) ∂mu)≤
      10*(∫p,theta L (U p)*‖U p‖^2*(∑i : Fin 4,(D eta i p)^2) ∂mu)+
      400*(∫p,eta p^2*theta L (U p)*‖F p‖^2 ∂mu) := by
  have hi := physical_p8_finite_data d s hg nu hnu X he eta heta L hL
  obtain ⟨hl,hr,hbalance⟩ := actual_p8_clifford_energy d s hg nu hnu X he eta heta L hL
  exact integrated_p8_energy _ L hL eta _ _ _ hi.energy_integrable
    hi.boundary_integrable hi.force_integrable hl hr hbalance

/-- Actual same-field Caccioppoli estimate. Its hypotheses contain neither
an energy identity nor a smooth representative nor an approximant equation. -/
theorem actual_p8_caccioppoli
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X)
    (eta : Point→ℝ) (heta : scalarTest eta) (L : ℝ) (hL : 0<L) :
    let U := fieldVector (physicalField d s nu X)
    let J := weakGradient (physicalWeakDerivative d s nu hnu X)
    let F := actualForce (approximation d s) (physicalField d s nu X)
    let mu := halfSpaceMeasure.restrict (tsupport eta)
    (∫p,∑i : Fin 4,(p8Psi L eta U J p i)^2 ∂mu)≤
      12800*((∫p,theta L (U p)*‖U p‖^2*(∑i : Fin 4,(D eta i p)^2) ∂mu)+
        (∫p,eta p^2*theta L (U p)*‖F p‖^2 ∂mu)) := by
  have hi := physical_p8_finite_data d s hg nu hnu X he eta heta L hL
  obtain ⟨hl,hr,hbalance⟩ := actual_p8_clifford_energy d s hg nu hnu X he eta heta L hL
  exact integrated_p8_caccioppoli _ L hL eta _ _ _ hi.energy_integrable
    hi.boundary_integrable hi.force_integrable hi.psi_integrable hl hr hbalance

end KWWeakClifford
