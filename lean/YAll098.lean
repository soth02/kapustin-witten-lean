/- Packet 098, lane C -- universal ACTUAL `Y` correspondence. -/
import YRows0098
import YRows1098
import YRows2098
import YRows3098
import YRows4098
import YRows5098

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWYAll098

open KWPhysK2096 KWSparse097

/-- **Universal actual `Y = Dᵀ C` correspondence** on the open height interval. -/
theorem Y096_eq_Ytab097 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (i j : Fin 24) :
    Y096 t i j = Ytab097 t i j := by
  fin_cases i
  · exact KWYRows0098.Y096_eq_Ytab097_row0 h0 h1 j
  · exact KWYRows0098.Y096_eq_Ytab097_row1 h0 h1 j
  · exact KWYRows0098.Y096_eq_Ytab097_row2 h0 h1 j
  · exact KWYRows0098.Y096_eq_Ytab097_row3 h0 h1 j
  · exact KWYRows1098.Y096_eq_Ytab097_row4 h0 h1 j
  · exact KWYRows1098.Y096_eq_Ytab097_row5 h0 h1 j
  · exact KWYRows1098.Y096_eq_Ytab097_row6 h0 h1 j
  · exact KWYRows1098.Y096_eq_Ytab097_row7 h0 h1 j
  · exact KWYRows2098.Y096_eq_Ytab097_row8 h0 h1 j
  · exact KWYRows2098.Y096_eq_Ytab097_row9 h0 h1 j
  · exact KWYRows2098.Y096_eq_Ytab097_row10 h0 h1 j
  · exact KWYRows2098.Y096_eq_Ytab097_row11 h0 h1 j
  · exact KWYRows3098.Y096_eq_Ytab097_row12 h0 h1 j
  · exact KWYRows3098.Y096_eq_Ytab097_row13 h0 h1 j
  · exact KWYRows3098.Y096_eq_Ytab097_row14 h0 h1 j
  · exact KWYRows3098.Y096_eq_Ytab097_row15 h0 h1 j
  · exact KWYRows4098.Y096_eq_Ytab097_row16 h0 h1 j
  · exact KWYRows4098.Y096_eq_Ytab097_row17 h0 h1 j
  · exact KWYRows4098.Y096_eq_Ytab097_row18 h0 h1 j
  · exact KWYRows4098.Y096_eq_Ytab097_row19 h0 h1 j
  · exact KWYRows5098.Y096_eq_Ytab097_row20 h0 h1 j
  · exact KWYRows5098.Y096_eq_Ytab097_row21 h0 h1 j
  · exact KWYRows5098.Y096_eq_Ytab097_row22 h0 h1 j
  · exact KWYRows5098.Y096_eq_Ytab097_row23 h0 h1 j

end KWYAll098
