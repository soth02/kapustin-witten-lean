import Transfer524
import Delta351
import RPde466
set_option autoImplicit false
namespace KWGT231BarB

theorem hgrad_consumer (hMP : HalfBallMinPrinciple) (hT : SliceComparisonTransfer)
    (d : KWTargetApproximation.Data) (hV : KWTargetApproximation.ValidData d)
    (hSD : KWMinimumTarget.ScalarData d) (hSE : KWRootL1eAdapter247.ScalarEnd d) :
    KWRootTailDecayHGrad289.HGRAD d :=
  KWHGradGIn351.hgrad_of_scalarEnd_lap d hV hSD hSE
    (gt231_of_minPrinciple_transfer hMP hT)

theorem aotyped_consumer (hMP : HalfBallMinPrinciple) (hT : SliceComparisonTransfer)
    (d : KWTargetApproximation.Data) (hSD : KWMinimumTarget.ScalarData d) :
    KWEnergyStepC3S11Lean245.AOTyped d :=
  KWRPde466.aoTyped_of_gt231 d hSD (gt231_of_minPrinciple_transfer hMP hT)

end KWGT231BarB
