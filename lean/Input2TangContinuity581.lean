import Input2ActualAngularPrincipal268
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators

namespace Input2TangContinuity581

theorem principal_continuous (j : Fin 3) :
    Continuous (fun z : CValue => KWPairPrincipal314.principal j z) := by
  let P : CValue →ₗ[ℂ] CValue :=
    { toFun := KWPairPrincipal314.principal j
      map_add' := KWLeibSmul359.principal_add j
      map_smul' := KWLeibSmul359.principal_smul j }
  exact P.continuous_of_finiteDimensional

theorem radialGamma_continuous :
    Continuous (fun x : Euc3 × CValue =>
      Input2ActualRadialClifford268.radialGamma (fun j => x.1 j) x.2) := by
  unfold Input2ActualRadialClifford268.radialGamma
  apply continuous_finset_sum
  intro j _
  exact (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj j).continuous.comp continuous_fst)).smul
      ((principal_continuous j).comp continuous_snd)

theorem tangentialC_continuous (j : Fin 3) :
    Continuous (fun x : Euc3 × CValue =>
      Input2ActualAngularPrincipal268.tangentialC (fun i => x.1 i) j x.2) := by
  unfold Input2ActualAngularPrincipal268.tangentialC
  exact (radialGamma_continuous.comp
    (continuous_fst.prod_mk ((principal_continuous j).comp continuous_snd))).neg.sub
      ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj j).continuous.comp continuous_fst)).smul continuous_snd)

end Input2TangContinuity581
