import KWComparisonGauge
import KWTwoStrandReference

open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWReferenceCurvature (datum)

namespace KWComparisonGaugeConsumer

theorem genuinely_bent :
    ∃ (s : Amplitude) (ν C : ℝ) (v : Correction), 0 < ν ∧ ν < 1/4 ∧
      gamma datum s 0 0 2 ≠ gamma datum 0 0 0 2 ∧ Good datum ν C s v ∧
      KWBentTrace.HasTrace datum s v ∧ KWFiniteBoundary.ExplicitEstimate datum s v ν ∧
        KWComparisonGauge.DefectBound datum s v := by
  obtain ⟨_,_,profiles,hd,_,_⟩ := KWTwoStrandReference.reference_minimum
  obtain ⟨ν,hn,hq,C,_,ρ,hρ,_,_,_,solve⟩ :=
    KWComparisonGauge.fixed_profiles datum.profile hd.2.2.2.2.2.1
  have pos : 0 < ρ/2 := half_pos hρ
  have small : amplitudeSize ![ρ/2,0] < ρ := by
    simpa [amplitudeSize,abs_of_pos pos] using half_lt_self hρ
  obtain ⟨_,_,v,good,tr,est,gauge⟩ := solve ![ρ/2,0] small
  refine ⟨![ρ/2,0],ν,C,v,hn,hq,?_,good,tr,est,gauge⟩
  change (ρ/2)*datum.profile 0 0 ≠ 0*datum.profile 0 0
  simpa [profiles] using pos.ne'

end KWComparisonGaugeConsumer

#print axioms KWComparisonGauge.physical_comparison
#print axioms KWComparisonGauge.background_error
#print axioms KWComparisonGauge.change_background
#print axioms KWComparisonGauge.correction_gauge
#print axioms KWComparisonGauge.full_gauge
#print axioms KWComparisonGauge.full_defect
#print axioms KWComparisonGauge.fixed_profiles
#print axioms KWComparisonGaugeConsumer.genuinely_bent
