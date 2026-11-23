/-
Packet 098 -- **P098, unconditional.**

`physical_matrix_eq098` says that the ACTUAL derivative-defined physical matrix
of `PhysicalData096` equals the unchanged frozen 097 structural table, at every
interior height `0 < h < 1` and every one of the 48 x 48 coordinate pairs.

No coefficient, derivative, sign, cross-zero, partition, Gram or other structural
premise survives: the three lane suppliers are discharged here, not assumed.

  lane A  `KWDiagAll098.B096_eq_Btab097` / `.H096_eq_Htab097`   (via CoefficientJoin098)
  lane B  `KWLaneB1098.hasDerivAt_Btab098`, `KWLaneB2098.Htab_sub_dBtab098`
  lane C  `KWSAll098.S096_eq_Stab097098`                        (via CoefficientJoin098)

and the accepted structural assembly `KWJoin097.phys_eq_asm097`.
-/
import CoefficientJoin098
import LaneB1098
import LaneB2098

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPhysicalBridge098

open KWPhysK2096 KWSparse097

/-- **Universal R, unconditional.**  `R = H - B'` with the ACTUAL derivative. -/
theorem R096_eq_Rtab098_all (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    R096 h i j = Rtab097 h i j :=
  R096_eq_Rtab098_of_table h h0 h1
    (fun i j => KWLaneB1098.hasDerivAt_Btab098 h0 h1 i j)
    (fun i j => KWLaneB2098.Htab_sub_dBtab098 h0 h1 i j) i j

/-- **P098.** -/
theorem physical_matrix_eq098 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (a b : Fin 48) :
    Kphys2_096 h a b = KWJoin097.KtabAsm097 h a b :=
  physical_matrix_eq098_of_table h h0 h1
    (fun i j => KWLaneB1098.hasDerivAt_Btab098 h0 h1 i j)
    (fun i j => KWLaneB2098.Htab_sub_dBtab098 h0 h1 i j) a b

end KWPhysicalBridge098
