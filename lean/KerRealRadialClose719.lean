import RadialFactor719
import RadialSlices719
import RadialAngularValues719
import CartesianJet719
import RadialMutation719
import FlatMeasure719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718

/-- Direct consumer of the fixed 715 schema, with no operator-valued premise. -/
theorem typed_IFactor :
    KWKerRealImports715.RadialFactorization XiTest dRTest OmegaTest UTest invRTest :=
  IFactor_proved

theorem closed_tests_nonempty : Nonempty RadialTest := ⟨radialTestWitness⟩

theorem closed_tests_boundary (f : RadialTest) :
    f.val 0 = 0 ∧ f.val equatorVec = 0 :=
  ⟨test_zero_off_source f source_no_origin, test_zero_off_source f source_no_equator⟩

end KWKerRealRadialClose719
