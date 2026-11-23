import KerRealKernelZero228
import KWRootTerminal075
import Input1AngularBounds034

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace Input1KernelAssembly
open KWTargetApproximation KWMinimumTarget KWE3HExt146 KWCoreLowerBoundTyped161

/-- The original completed operator has trivial kernel under the two remaining
analytic assumptions. The previously supplied angular bound is proved in 1506. -/
theorem kernel_eq_bot
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941) (d : Data) :
    ∀ _hd : ValidData d, ScalarData d →
      ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ :=
  KWRootTerminal075.hROOT_of_ker_real d
    (KerRealKernelZero228.kerreal_1219_228 hReg Input1AngularBounds034.angular_bounds hS d)

end Input1KernelAssembly
#print axioms Input1KernelAssembly.kernel_eq_bot
