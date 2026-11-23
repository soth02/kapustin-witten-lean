import Input1KernelAssembly
import Input1GuardedHBound1184
import CoreTFromStepC3OnS705

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace Input1LowerBound
open KWTargetApproximation KWMinimumTarget

/-- Input 1 on the original datum, with the exact unproved analytic inputs
stated explicitly. CoreT and the Rellich selection are supplied at the radius
selected on this same datum. -/
theorem core_lower_bound
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941) (d : Data) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∃ C0 : ℝ, 0 < C0 ∧
      KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1GuardedHBound1184.hcoercive_guarded_hb1184 d
    (KWCoreSymHC3Lean218.hSYM_actual d)
    (Input1KernelAssembly.kernel_eq_bot hReg hS d)
    (Input1GuardedEndpointHsymHrk1181.hsel_of_guarded_coreT1181 d
      (KWCoreTFromStepC3OnS705.coreT_of_scalarData d))

end Input1LowerBound
#print axioms Input1LowerBound.core_lower_bound
