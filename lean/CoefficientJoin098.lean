/-
Packet 098 -- the coefficient join that does NOT depend on lane B.

`S096 = Stab097` (lane C) and `B096/H096 = Btab097/Htab097` (lane A) are
discharged here, unconditionally.  The ONLY surviving hypotheses are the two
purely table-side facts owned by lane B:

  * `HasDerivAt (fun t => Btab097 t i j) (dBtab097 h i j) h`
  * `Htab097 h i j - dBtab097 h i j = Rtab097 h i j`

Both are statements about the frozen tables alone; no actual 096 object appears
in them.  This module is the honest fallback if lane B does not land, and it is
also the shortest audit path for the lane-A/lane-C mathematics.
-/
import PhysicalCoefficientBridge098
import DiagonalProducts098
import SAll098

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPhysicalBridge098

open KWPhysK2096 KWSparse097

/-- Lane A, repackaged in the shape the parent join consumes. -/
theorem laneA_B098 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (i j : Fin 24) :
    B096 t i j = Btab097 t i j :=
  KWDiagAll098.B096_eq_Btab097 ht0 ht1 i j

theorem laneA_H098 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    H096 h i j = Htab097 h i j :=
  KWDiagAll098.H096_eq_Htab097 h0 h1 i j

/-- Lane C, unconditional. -/
theorem laneC_S098 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    S096 h i j = Stab097 h i j :=
  KWSAll098.S096_eq_Stab097098 h0 h1 i j

/-- **Universal R, with only the two table-side lane-B facts left open.** -/
theorem R096_eq_Rtab098_of_table (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hdB : ∀ i j : Fin 24, HasDerivAt (fun t : ℝ => Btab097 t i j) (dBtab097 h i j) h)
    (hRt : ∀ i j : Fin 24, Htab097 h i j - dBtab097 h i j = Rtab097 h i j)
    (i j : Fin 24) :
    R096 h i j = Rtab097 h i j :=
  R096_eq_Rtab098 h0 h1 (fun t ht0 ht1 i j => laneA_B098 t ht0 ht1 i j)
    (fun i j => laneA_H098 h0 h1 i j) hdB hRt i j

/-- **P098, with only the two table-side lane-B facts left open.**  Every ACTUAL
096 object -- the products and the coupling block, including its actual `X`
derivative -- is discharged. -/
theorem physical_matrix_eq098_of_table (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hdB : ∀ i j : Fin 24, HasDerivAt (fun t : ℝ => Btab097 t i j) (dBtab097 h i j) h)
    (hRt : ∀ i j : Fin 24, Htab097 h i j - dBtab097 h i j = Rtab097 h i j)
    (a b : Fin 48) :
    Kphys2_096 h a b = KWJoin097.KtabAsm097 h a b :=
  physical_matrix_eq098_of_lanes h0 h1 (fun t ht0 ht1 i j => laneA_B098 t ht0 ht1 i j)
    (fun i j => laneA_H098 h0 h1 i j) hdB hRt (fun i j => laneC_S098 h0 h1 i j) a b

end KWPhysicalBridge098
