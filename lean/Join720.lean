import Join682
import Main707
import Main
set_option autoImplicit false
namespace KWHBar720
open KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247 KWRootTailDecayHGrad289
 theorem hbar : KWHBarRoute659.L6 := KWHBar682.hbar_of_L1 KWHBar707.l1
 theorem hgrad (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (hGT : KWHGradGT313.GT231) : HGRAD d :=
  KWHGrad651.hgrad_of_hBar d hd hs hGT (hbar d hd hs)
end KWHBar720
