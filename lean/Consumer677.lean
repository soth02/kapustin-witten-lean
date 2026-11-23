import Planar677
import Contract662
set_option autoImplicit false
namespace KWHBar677
open KWHBarRoute659

theorem hbar_consumer (h1 : L1) (h2 : L2) (h3 : L3sphere) (h4 : L4) : L6 :=
  KWHBar662.leaf6_of_leaves h1 h2 (l3_of_sphere h3) h4

theorem hgrad_consumer (h1 : L1) (h2 : L2) (h3 : L3sphere) (h4 : L4)
    (hGT : KWHGradGT313.GT231) (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d) :
    KWRootTailDecayHGrad289.HGRAD d :=
  KWHBar662.hgrad_consumer h1 h2 (l3_of_sphere h3) h4 hGT d hd hs
end KWHBar677
