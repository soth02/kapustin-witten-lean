/- Packet 098, lane C -- frozen `Xtab097` derivative, rows (0, 1, 2, 3).
   Every right-hand side is PARSED from the frozen 097 tables. -/
import XDerivCore098

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWXDRows0098

open KWPhysK2096 KWSparse097 KWXDeriv098

theorem xdrow0 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 0 j) (dXtab097 h 0 j) h := by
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
  · exact xshape1 h0 h1
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape2
  · exact xshape0
  · exact xshape0

theorem xdrow1 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 1 j) (dXtab097 h 1 j) h := by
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
  · exact xshape1 h0 h1
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape2
  · exact xshape0

theorem xdrow2 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 2 j) (dXtab097 h 2 j) h := by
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
  · exact xshape0
  · exact xshape1 h0 h1
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape2

theorem xdrow3 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 3 j) (dXtab097 h 3 j) h := by
  fin_cases j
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
  · exact xshape0

end KWXDRows0098
