/- Packet 098, lane C -- **the required universal `S` correspondence**.

`S096 h i j = -deriv (fun t => X096 t i j) h + Y096 h i j - Y096 h j i + Z096 h i j`
with the ACTUAL derivative.  The three actual inputs are the universal `Y`
correspondence (this lane), the actual `X` derivative (this lane, transported from
the accepted universal `X` identity by derivative uniqueness) and the ACCEPTED
universal `Z` identity `KWCoupAll097.Z096_eq_Ztab097`.  The remaining step is the
scalar table identity, a rational-function identity in independent `(h, s)`. -/
import YAll098
import XDAll098
import SRows0098
import SRows1098
import SRows2098
import SRows3098
import SRows4098
import SRows5098
import CouplingZAll097

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSAll098

open KWPhysK2096 KWSparse097

/-- The scalar identity on the frozen tables, universal in both indices. -/
theorem sscal {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    -dXtab097 h i j + Ytab097 h i j - Ytab097 h j i + Ztab097 h i j = Stab097 h i j := by
  fin_cases i
  · exact KWSRows0098.sscal_row0 h0 h1 j
  · exact KWSRows0098.sscal_row1 h0 h1 j
  · exact KWSRows0098.sscal_row2 h0 h1 j
  · exact KWSRows0098.sscal_row3 h0 h1 j
  · exact KWSRows1098.sscal_row4 h0 h1 j
  · exact KWSRows1098.sscal_row5 h0 h1 j
  · exact KWSRows1098.sscal_row6 h0 h1 j
  · exact KWSRows1098.sscal_row7 h0 h1 j
  · exact KWSRows2098.sscal_row8 h0 h1 j
  · exact KWSRows2098.sscal_row9 h0 h1 j
  · exact KWSRows2098.sscal_row10 h0 h1 j
  · exact KWSRows2098.sscal_row11 h0 h1 j
  · exact KWSRows3098.sscal_row12 h0 h1 j
  · exact KWSRows3098.sscal_row13 h0 h1 j
  · exact KWSRows3098.sscal_row14 h0 h1 j
  · exact KWSRows3098.sscal_row15 h0 h1 j
  · exact KWSRows4098.sscal_row16 h0 h1 j
  · exact KWSRows4098.sscal_row17 h0 h1 j
  · exact KWSRows4098.sscal_row18 h0 h1 j
  · exact KWSRows4098.sscal_row19 h0 h1 j
  · exact KWSRows5098.sscal_row20 h0 h1 j
  · exact KWSRows5098.sscal_row21 h0 h1 j
  · exact KWSRows5098.sscal_row22 h0 h1 j
  · exact KWSRows5098.sscal_row23 h0 h1 j

/-- **Lane C target.**  The ACTUAL coupling block equals the frozen `Stab097`
at every interior height and every coordinate pair, with no premise. -/
theorem S096_eq_Stab097098 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    S096 h i j = Stab097 h i j := by
  have hm1 : (-1 : ℝ) < h := by linarith
  have hx : deriv (fun t : ℝ => X096 t i j) h = dXtab097 h i j :=
    KWXDAll098.deriv_X096_eq hm1 h1 i j
  have hy1 : Y096 h i j = Ytab097 h i j := KWYAll098.Y096_eq_Ytab097 h0 h1 i j
  have hy2 : Y096 h j i = Ytab097 h j i := KWYAll098.Y096_eq_Ytab097 h0 h1 j i
  have hz : Z096 h i j = Ztab097 h i j := KWCoupAll097.Z096_eq_Ztab097 hm1 h1 i j
  rw [S096, hx, hy1, hy2, hz]
  exact sscal h0 h1 i j

end KWSAll098
