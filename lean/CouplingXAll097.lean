import SourceCheck096
/-
Packet 097, lane B -- the UNIVERSAL actual X correspondence on all 576 index pairs.
Assembled from the 24 compiled row identities; no premise is added.
-/
import XRows0097
import XRows1097
import XRows2097
import XRows3097
import XRows4097
import XRows5097

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCoupAll097X

open KWPhysK2096 KWSparse097

/-- **Lane B universal X identity.** -/
theorem X096_eq_Xtab097 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (i j : Fin 24) :
    X096 t i j = Xtab097 t i j := by
  fin_cases i
  · exact KWXRows0097.X096_eq_Xtab097_row0 h0 h1 j
  · exact KWXRows0097.X096_eq_Xtab097_row1 h0 h1 j
  · exact KWXRows0097.X096_eq_Xtab097_row2 h0 h1 j
  · exact KWXRows0097.X096_eq_Xtab097_row3 h0 h1 j
  · exact KWXRows1097.X096_eq_Xtab097_row4 h0 h1 j
  · exact KWXRows1097.X096_eq_Xtab097_row5 h0 h1 j
  · exact KWXRows1097.X096_eq_Xtab097_row6 h0 h1 j
  · exact KWXRows1097.X096_eq_Xtab097_row7 h0 h1 j
  · exact KWXRows2097.X096_eq_Xtab097_row8 h0 h1 j
  · exact KWXRows2097.X096_eq_Xtab097_row9 h0 h1 j
  · exact KWXRows2097.X096_eq_Xtab097_row10 h0 h1 j
  · exact KWXRows2097.X096_eq_Xtab097_row11 h0 h1 j
  · exact KWXRows3097.X096_eq_Xtab097_row12 h0 h1 j
  · exact KWXRows3097.X096_eq_Xtab097_row13 h0 h1 j
  · exact KWXRows3097.X096_eq_Xtab097_row14 h0 h1 j
  · exact KWXRows3097.X096_eq_Xtab097_row15 h0 h1 j
  · exact KWXRows4097.X096_eq_Xtab097_row16 h0 h1 j
  · exact KWXRows4097.X096_eq_Xtab097_row17 h0 h1 j
  · exact KWXRows4097.X096_eq_Xtab097_row18 h0 h1 j
  · exact KWXRows4097.X096_eq_Xtab097_row19 h0 h1 j
  · exact KWXRows5097.X096_eq_Xtab097_row20 h0 h1 j
  · exact KWXRows5097.X096_eq_Xtab097_row21 h0 h1 j
  · exact KWXRows5097.X096_eq_Xtab097_row22 h0 h1 j
  · exact KWXRows5097.X096_eq_Xtab097_row23 h0 h1 j

end KWCoupAll097X
