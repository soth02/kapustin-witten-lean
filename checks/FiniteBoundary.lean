import KWFiniteBoundary
import KWTwoStrandReference

open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWReferenceCurvature (datum)

namespace KWFiniteBoundaryConsumer

theorem genuinely_bent :
    ∃ (s : Amplitude) (ν C : ℝ) (v : Correction), 0 < ν ∧ ν < 1/4 ∧
      gamma datum s 0 0 2 ≠ gamma datum 0 0 0 2 ∧ Good datum ν C s v ∧
      KWBentTrace.HasTrace datum s v ∧ KWFiniteBoundary.ExplicitEstimate datum s v ν := by
  obtain ⟨_,_,profiles,hd,_,_⟩ := KWTwoStrandReference.reference_minimum
  obtain ⟨ν,hn,hq,C,_,ρ,hρ,_,_,_,solve⟩ :=
    KWFiniteBoundary.fixed_profiles datum.profile hd.2.2.2.2.2.1
  have pos : 0 < ρ/2 := half_pos hρ
  have small : amplitudeSize ![ρ/2,0] < ρ := by
    simpa [amplitudeSize,abs_of_pos pos] using half_lt_self hρ
  obtain ⟨_,_,v,good,tr,est⟩ := solve ![ρ/2,0] small
  refine ⟨![ρ/2,0],ν,C,v,hn,hq,?_,good,tr,est⟩
  change (ρ/2)*datum.profile 0 0 ≠ 0*datum.profile 0 0
  simpa [profiles] using pos.ne'

end KWFiniteBoundaryConsumer

#print axioms KWBentCorner.regularSet_open
#print axioms KWBentCorner.front_mem
#print axioms KWBentCorner.spin_smooth
#print axioms KWBentCorner.spin_agrees
#print axioms KWBentCorner.normal_analytic
#print axioms KWBentCorner.physical_series
#print axioms KWBentTrace.front_smooth
#print axioms KWBentTrace.model_agrees
#print axioms KWBentTrace.uniform_trace
#print axioms KWBentTrace.trace_of_good
#print axioms KWBentTrace.fixed_profiles
#print axioms KWChargeOneCorner.model_agrees
#print axioms KWChargeOneCorner.model_analytic
#print axioms KWChargeOneCorner.comparison_analytic
#print axioms KWChargeOneCorner.approximation_identity
#print axioms KWChargeOneCorner.comparison_smooth
#print axioms KWChargeOneCorner.comparison_front
#print axioms KWFiniteBoundary.fermi_norm
#print axioms KWFiniteBoundary.explicit_estimate
#print axioms KWFiniteBoundary.fixed_profiles
#print axioms KWFiniteBoundaryConsumer.genuinely_bent
