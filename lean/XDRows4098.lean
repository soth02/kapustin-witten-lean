/- Packet 098, lane C -- frozen `Xtab097` derivative, rows (16, 17, 18, 19).
   Every right-hand side is PARSED from the frozen 097 tables. -/
import XDerivCore098

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWXDRows4098

open KWPhysK2096 KWSparse097 KWXDeriv098

theorem xdrow16 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 16 j) (dXtab097 h 16 j) h := by
  fin_cases j
  · exact xshape0
  · exact xshape4 h0 h1
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape3
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0

theorem xdrow17 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 17 j) (dXtab097 h 17 j) h := by
  fin_cases j
  · exact xshape0
  · exact xshape0
  · exact xshape4 h0 h1
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape3
  · exact xshape0
  · exact xshape0
  · exact xshape0

theorem xdrow18 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 18 j) (dXtab097 h 18 j) h := by
  fin_cases j
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape2
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape4 h0 h1
  · exact xshape0
  · exact xshape0

theorem xdrow19 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 19 j) (dXtab097 h 19 j) h := by
  fin_cases j
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape2
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape4 h0 h1
  · exact xshape0

end KWXDRows4098
