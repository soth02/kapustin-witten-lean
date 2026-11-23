import Sign531
import Epsilon527
set_option autoImplicit false
namespace KWGT231Repair531

theorem seam_identity : KWGT231MinA.HalfBallMinPrinciple ↔ KWGT231BarB.HalfBallMinPrinciple := Iff.rfl

theorem gt231 : KWHGradGT313.GT231 :=
  gt231_of_minPrinciple (seam_identity.mp KWGT231Min527.halfBallMinPrinciple)

theorem hgrad_consumer (d : KWTargetApproximation.Data)
    (hV : KWTargetApproximation.ValidData d) (hSD : KWMinimumTarget.ScalarData d)
    (hSE : KWRootL1eAdapter247.ScalarEnd d) : KWRootTailDecayHGrad289.HGRAD d :=
  KWHGradGIn351.hgrad_of_scalarEnd_lap d hV hSD hSE gt231

theorem aotyped_consumer (d : KWTargetApproximation.Data) (hSD : KWMinimumTarget.ScalarData d) :
    KWEnergyStepC3S11Lean245.AOTyped d := KWRPde466.aoTyped_of_gt231 d hSD gt231
end KWGT231Repair531
