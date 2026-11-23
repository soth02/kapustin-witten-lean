import Input1UnconditionalRegularity
import Input1FirstOrderComplete

set_option autoImplicit false
namespace Input1Unconditional

/-- The accepted first-order spectral exclusion on the original closed interval. -/
theorem spectral_exclusion : KerRealPositiveIntervalImports941.SourceISpecPositive941 :=
  Input1FirstOrderComplete.spectral_exclusion interior_regularity

/-- Input 1 on every original valid scalar datum, without an elliptic-regularity premise. -/
theorem core_lower_bound (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1FirstOrderComplete.core_lower_bound interior_regularity d

end Input1Unconditional
