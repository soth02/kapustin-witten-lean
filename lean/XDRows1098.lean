/- Packet 098, lane C -- frozen `Xtab097` derivative, rows (4, 5, 6, 7).
   Every right-hand side is PARSED from the frozen 097 tables. -/
import XDerivCore098

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWXDRows1098

open KWPhysK2096 KWSparse097 KWXDeriv098

theorem xdrow4 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 4 j) (dXtab097 h 4 j) h := by
  fin_cases j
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

theorem xdrow5 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 5 j) (dXtab097 h 5 j) h := by
  fin_cases j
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

theorem xdrow6 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 6 j) (dXtab097 h 6 j) h := by
  fin_cases j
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
  · exact xshape0
  · exact xshape0

theorem xdrow7 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 7 j) (dXtab097 h 7 j) h := by
  fin_cases j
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
  · exact xshape0

end KWXDRows1098
