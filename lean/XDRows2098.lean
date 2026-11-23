/- Packet 098, lane C -- frozen `Xtab097` derivative, rows (8, 9, 10, 11).
   Every right-hand side is PARSED from the frozen 097 tables. -/
import XDerivCore098

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWXDRows2098

open KWPhysK2096 KWSparse097 KWXDeriv098

theorem xdrow8 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 8 j) (dXtab097 h 8 j) h := by
  fin_cases j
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

theorem xdrow9 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 9 j) (dXtab097 h 9 j) h := by
  fin_cases j
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape1 h0 h1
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
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0

theorem xdrow10 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 10 j) (dXtab097 h 10 j) h := by
  fin_cases j
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape1 h0 h1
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
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0

theorem xdrow11 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 11 j) (dXtab097 h 11 j) h := by
  fin_cases j
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape1 h0 h1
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
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0

end KWXDRows2098
