import A3ScalarForcingHolder
import A3ScalarRescaleDefs

/-! One explicit classical scalar interior input, separate from the
four-dimensional first-order estimate. This file does not prove Schauder.
Euclidean interior Schauder estimates on a finite cover of the nested cubes,
together with fixed finite-dimensional norm equivalence, justify the stated
cubical form as written analysis. No singular domain or KW input is hidden. -/
noncomputable section
namespace KWA3ScalarSchauder
open KWA3ScalarForcingHolder Set
open KWA3ScalarRescaleDefs (hessian laplacian)
open scoped ContDiff

def innerScalarBall : Set Spatial := Metric.ball 0 (1/8)

/-- Named, unproved classical input. The derivative arrays are actual
coordinate derivatives, not supplied jets. Smoothness is assumed only on
the larger open cube. The source value and modulus are separate premises. -/
def ClassicalScalarSchauder : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ f : Spatial → ℝ,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall →
    ∀ g : Spatial → ℝ, (∀z∈scalarBall, laplacian f z=g z) →
    ∀ A F : ℝ, 0≤A → 0≤F →
    (∀z∈scalarBall, |f z|≤A) →
    (∀z∈scalarBall, |g z|≤F) →
    (∀z∈scalarBall, ∀w∈scalarBall, |g z-g w|≤F*(dist z w)^(1/3 : ℝ)) →
    (∀z∈innerScalarBall, ‖hessian f z‖≤C*(A+F)) ∧
    (∀z∈innerScalarBall, ∀w∈innerScalarBall,
      ‖hessian f z-hessian f w‖≤C*(A+F)*(dist z w)^(1/3 : ℝ))

/-- The actual exponential forcing supplies both required source bounds.
The resulting constant precedes the small value scale S and the function. -/
theorem semilinear_schauder (hSch : ClassicalScalarSchauder)
    (M A L : ℝ) (hM : 0≤M) (hA : 0≤A) (hL : 0≤L) :
    ∃ C : ℝ, 0≤C ∧ ∀ S : ℝ, 0≤S → ∀ V : Spatial → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) V scalarBall →
      (∀z∈scalarBall, laplacian V z=forcing V z) →
      (∀z∈scalarBall, |V z|≤M) →
      (∀z∈scalarBall, |V z|≤A*S) →
      (∀z∈scalarBall, ∀w∈scalarBall, |V z-V w|≤L*S*dist z w) →
      (∀z∈innerScalarBall, ‖hessian V z‖≤C*S) ∧
      (∀z∈innerScalarBall, ∀w∈innerScalarBall,
        ‖hessian V z-hessian V w‖≤C*S*(dist z w)^(1/3 : ℝ)) := by
  obtain ⟨D,hD,hEstimate⟩ := hSch
  obtain ⟨F,hF,hForcing⟩ := forcing_holder M A L hM hA hL
  refine ⟨D*(A+F),by positivity,?_⟩
  intro S hS V hSmooth hPDE hBound hValue hLip
  have hRHS := hForcing S hS V hBound hValue hLip
  have h := hEstimate V hSmooth (forcing V) hPDE (A*S) (F*S)
    (mul_nonneg hA hS) (mul_nonneg hF hS) hValue hRHS.1 hRHS.2
  have hc : D*(A*S+F*S)=D*(A+F)*S := by ring
  simpa only [hc] using h

end KWA3ScalarSchauder
