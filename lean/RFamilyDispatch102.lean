/-
Packet 102, lane C (part 2/2) -- **the universal table-to-family dispatch**.

Every one of the 576 `Fin 24 x Fin 24` entries of the accepted frozen table
`KWSparse097.Rtab097N` -- the 132 explicit clauses and the 444 default zeros --
lies in the parent-frozen family `KWRFamily102.RFamily102`, on `0 < h`,
`0 < s`, `h^2 + s^2 = 1` alone.  No sampling: `fin_cases` enumerates the
complete index pair and each leaf is closed by definitional matching against
one of the 27 shape memberships of `KWShapesC102`.

`split` on this generated matcher is unusable (its splitter generation resets
`maxHeartbeats`), so the packet-062/007 `fin_cases <;> assumption` route is used.
-/
import ShapesC102

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWRDispatch102

open KWRFamily102 KWSparse097 KWPhysK2096

/-- **Universal raw-table dispatch.**  All 576 pairs, no sampling. -/
theorem rtabN_family102 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1)
    (i j : Fin 24) : RFamily102 h s (Rtab097N i.val j.val h s) := by
  have k00 : RFamily102 h s 0 := KWShapesC102.shape00
  have k01 := KWShapesC102.shape01 hh hs hps
  have k02 := KWShapesC102.shape02 hh hs hps
  have k03 := KWShapesC102.shape03 hh hs hps
  have k04 := KWShapesC102.shape04 hh hs hps
  have k05 := KWShapesC102.shape05 hh hs hps
  have k06 := KWShapesC102.shape06 hh hs hps
  have k07 := KWShapesC102.shape07 hh hs hps
  have k08 := KWShapesC102.shape08 hh hs hps
  have k09 := KWShapesC102.shape09 hh hs hps
  have k10 := KWShapesC102.shape10 hh hs hps
  have k11 := KWShapesC102.shape11 hh hs hps
  have k12 := KWShapesC102.shape12 hh hs hps
  have k13 := KWShapesC102.shape13 hh hs hps
  have k14 := KWShapesC102.shape14 hh hs hps
  have k15 := KWShapesC102.shape15 hh hs hps
  have k16 := KWShapesC102.shape16 hh hs hps
  have k17 := KWShapesC102.shape17 hh hs hps
  have k18 := KWShapesC102.shape18 hh hs hps
  have k19 := KWShapesC102.shape19 hh hs hps
  have k20 := KWShapesC102.shape20 hh hs hps
  have k21 := KWShapesC102.shape21 hh hs hps
  have k22 := KWShapesC102.shape22 hh hs hps
  have k23 := KWShapesC102.shape23 hh hs hps
  have k24 := KWShapesC102.shape24 hh hs hps
  have k25 := KWShapesC102.shape25 hh hs hps
  have k26 := KWShapesC102.shape26 hh hs hps
  fin_cases i <;> fin_cases j <;> assumption

/-- **Actual-radius form.**  On the open interval, with `s = sq096 h`, every
entry of `Rtab097` lies in the frozen family. -/
theorem rtab_family102 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    RFamily102 h (sq096 h) (Rtab097 h i j) := by
  have hnn : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : 0 < sq096 h := Real.sqrt_pos.mpr hpos
  have hsq : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hnn
  have hps : h ^ 2 + sq096 h ^ 2 = 1 := by rw [hsq]; ring
  exact rtabN_family102 h0 hs hps i j

end KWRDispatch102
