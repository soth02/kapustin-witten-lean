/- Packet 098, lane C -- universal ACTUAL `X` derivative. -/
import XDRows0098
import XDRows1098
import XDRows2098
import XDRows3098
import XDRows4098
import XDRows5098

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWXDAll098

open KWPhysK2096 KWSparse097

/-- The frozen `Xtab097` has the frozen `dXtab097` as its derivative, at every
interior height and every coordinate pair. -/
theorem hasDerivAt_Xtab097 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (i j : Fin 24) :
    HasDerivAt (fun t : ℝ => Xtab097 t i j) (dXtab097 h i j) h := by
  fin_cases i
  · exact KWXDRows0098.xdrow0 h0 h1 j
  · exact KWXDRows0098.xdrow1 h0 h1 j
  · exact KWXDRows0098.xdrow2 h0 h1 j
  · exact KWXDRows0098.xdrow3 h0 h1 j
  · exact KWXDRows1098.xdrow4 h0 h1 j
  · exact KWXDRows1098.xdrow5 h0 h1 j
  · exact KWXDRows1098.xdrow6 h0 h1 j
  · exact KWXDRows1098.xdrow7 h0 h1 j
  · exact KWXDRows2098.xdrow8 h0 h1 j
  · exact KWXDRows2098.xdrow9 h0 h1 j
  · exact KWXDRows2098.xdrow10 h0 h1 j
  · exact KWXDRows2098.xdrow11 h0 h1 j
  · exact KWXDRows3098.xdrow12 h0 h1 j
  · exact KWXDRows3098.xdrow13 h0 h1 j
  · exact KWXDRows3098.xdrow14 h0 h1 j
  · exact KWXDRows3098.xdrow15 h0 h1 j
  · exact KWXDRows4098.xdrow16 h0 h1 j
  · exact KWXDRows4098.xdrow17 h0 h1 j
  · exact KWXDRows4098.xdrow18 h0 h1 j
  · exact KWXDRows4098.xdrow19 h0 h1 j
  · exact KWXDRows5098.xdrow20 h0 h1 j
  · exact KWXDRows5098.xdrow21 h0 h1 j
  · exact KWXDRows5098.xdrow22 h0 h1 j
  · exact KWXDRows5098.xdrow23 h0 h1 j

/-- **The ACTUAL derivative of the actual `X` entry equals the frozen table value.**
Derivative uniqueness, not an assumed derivative predicate, supplies it. -/
theorem deriv_X096_eq {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (i j : Fin 24) :
    deriv (fun t : ℝ => X096 t i j) h = dXtab097 h i j :=
  KWXDeriv098.deriv_X096_of_table h0 h1 i j (hasDerivAt_Xtab097 h0 h1 i j)

end KWXDAll098
