import Input3PhysicalSymbolRow0
import Input3PhysicalSymbolRow1
import Input3PhysicalSymbolRow2
import Input3PhysicalSymbolRow3
import Input3PhysicalSymbolRow4
import Input3PhysicalSymbolRow5
import Input3PhysicalSymbolRow6
import Input3PhysicalSymbolRow7
open KWTargetPerturbation KWMW268 KWFmu370 KWL0321 MWLitLprimePhysicalLinearMap772
set_option autoImplicit false
noncomputable section
namespace Input3RawSymbol

/-- Equality of all 24 true output coordinates, for arbitrary state, all 96
first-jet coordinates and arbitrary pole coefficient. -/
theorem symbol_eq (t : ℝ) (u : St) (d : Fin 4 → St) : symbol t u d = jets t u d := by
  funext r c
  fin_cases r <;> fin_cases c
  · exact symbol_r0_c0 ..
  · exact symbol_r0_c1 ..
  · exact symbol_r0_c2 ..
  · exact symbol_r1_c0 ..
  · exact symbol_r1_c1 ..
  · exact symbol_r1_c2 ..
  · exact symbol_r2_c0 ..
  · exact symbol_r2_c1 ..
  · exact symbol_r2_c2 ..
  · exact symbol_r3_c0 ..
  · exact symbol_r3_c1 ..
  · exact symbol_r3_c2 ..
  · exact symbol_r4_c0 ..
  · exact symbol_r4_c1 ..
  · exact symbol_r4_c2 ..
  · exact symbol_r5_c0 ..
  · exact symbol_r5_c1 ..
  · exact symbol_r5_c2 ..
  · exact symbol_r6_c0 ..
  · exact symbol_r6_c1 ..
  · exact symbol_r6_c2 ..
  · exact symbol_r7_c0 ..
  · exact symbol_r7_c1 ..
  · exact symbol_r7_c2 ..

/-- On every genuine differentiable field the unscaled raw KW operator
is the literal unpacking of the 772 physical matrix operator. -/
theorem physical_eq (U : Point → St) {p : Point} (h : DifferentiableAt ℝ U p) :
    Pstd (corrOf U) p=Input3Period.unpack (lphysSlab U p) :=
  (physical_jets U h).trans (symbol_eq ..).symm

end Input3RawSymbol
