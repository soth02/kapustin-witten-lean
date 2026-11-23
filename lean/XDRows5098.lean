/- Packet 098, lane C -- frozen `Xtab097` derivative, rows (20, 21, 22, 23).
   Every right-hand side is PARSED from the frozen 097 tables. -/
import XDerivCore098

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWXDRows5098

open KWPhysK2096 KWSparse097 KWXDeriv098

theorem xdrow20 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 20 j) (dXtab097 h 20 j) h := by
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
  · exact xshape2
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape0
  · exact xshape4 h0 h1

theorem xdrow21 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 21 j) (dXtab097 h 21 j) h := by
  fin_cases j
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

theorem xdrow22 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 22 j) (dXtab097 h 22 j) h := by
  fin_cases j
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

theorem xdrow23 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t 23 j) (dXtab097 h 23 j) h := by
  fin_cases j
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

end KWXDRows5098
