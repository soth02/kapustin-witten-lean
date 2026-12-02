import KWBoundaryField
import KWBoundaryComparison
import KWTwoStrandReference

open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWReferenceCurvature (datum)
open KWBoundaryComparison (KnotRemainder)

namespace KWBoundaryConsumer

/-- The estimate holds for a curve that actually moves on the released geometry. -/
theorem genuinely_bent :
    ∃ (s : Amplitude) (ν C : ℝ) (v : Correction), 0 < ν ∧ ν < 1/4 ∧
      gamma datum s 0 0 2 ≠ gamma datum 0 0 0 2 ∧
      Good datum ν C s v ∧ KnotRemainder datum s v ν := by
  obtain ⟨_, _, profiles, hd, _, _⟩ := KWTwoStrandReference.reference_minimum
  obtain ⟨ν,hn,hq,C,_,ρ,hρ,_,_,_,solve⟩ :=
    KWBoundaryComparison.fixed_profiles datum.profile hd.2.2.2.2.2.1
  have pos : 0 < ρ/2 := half_pos hρ
  have small : amplitudeSize ![ρ/2,0] < ρ := by
    simpa [amplitudeSize,abs_of_pos pos] using half_lt_self hρ
  obtain ⟨_,_,v,good,_,bound⟩ := solve ![ρ/2,0] small
  refine ⟨![ρ/2,0],ν,C,v,hn,hq,?_,good,bound⟩
  change (ρ/2)*datum.profile 0 0 ≠ 0*datum.profile 0 0
  simpa [profiles] using pos.ne'

end KWBoundaryConsumer

#print axioms KWBoundaryModel.model_equations
#print axioms KWBoundaryModel.static_gauge
#print axioms KWBoundaryModel.scalar_barrier
#print axioms KWBoundaryModel.scalar_gradient
#print axioms KWBoundaryModel.static_field
#print axioms KWBoundaryComparison.fixed_profiles
#print axioms KWBoundaryConsumer.genuinely_bent
