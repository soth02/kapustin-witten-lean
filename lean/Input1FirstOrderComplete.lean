import Input1ConeGraphWeak
import Input1FirstOrderRecovery
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWISpecSourceCompletion735
namespace Input1FirstOrderComplete

/-- Source exclusion on the closed interval for the original completed graph.
The only analytic input is the project's existing three-dimensional 759 theorem. -/
theorem spectral_exclusion (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity) :
    KerRealPositiveIntervalImports941.SourceISpecPositive941 := by
  intro lambda hl hu z he
  obtain ⟨f,hm,hf,hc,_,hOmega,_⟩ := Input1IntegralWeak1540.integral_eigen_testing z lambda he
  exact Input1FirstOrderRecovery.eigenvector_zero hReg lambda hl hu z he f hm hf hc hOmega
    (Input1ConeWeakLift.local_weak lambda z he f hm hf hc).2

/-- For each valid original datum and choice of scalar data, a positive
coercivity constant exists under the same 759 hypothesis already used by the kernel. -/
theorem core_lower_bound (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1LowerBound.core_lower_bound hReg (spectral_exclusion hReg) d

end Input1FirstOrderComplete
#print axioms Input1FirstOrderComplete.spectral_exclusion
#print axioms Input1FirstOrderComplete.core_lower_bound
