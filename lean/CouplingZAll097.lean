import SourceCheck096
/-
Packet 097, lane B -- the UNIVERSAL actual Z correspondence on all 576 index pairs.
Assembled from the 24 compiled row identities; no premise is added.
-/
import CouplingAll097
import CouplingRowsB097
import CouplingRowsC097
import CouplingRowsD097
import CouplingRowsE097
import CouplingRowsF097
import CouplingRowsG097

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCoupAll097

open KWPhysK2096 KWSparse097

/-- **Lane B universal Z identity.**  The actual `Z096` built from the frozen 055
actions equals the emitted sparse table at every index pair and every interior height. -/
theorem Z096_eq_Ztab097 {t : ℝ} (h0 : -1 < t) (h1 : t < 1) (i j : Fin 24) :
    Z096 t i j = Ztab097 t i j := by
  fin_cases i
  · exact KWCoup097.Z096_eq_Ztab097_row0 h0 h1 j
  · exact KWCoupB097.Z096_eq_Ztab097_row1 h0 h1 j
  · exact KWCoupB097.Z096_eq_Ztab097_row2 h0 h1 j
  · exact KWCoupB097.Z096_eq_Ztab097_row3 h0 h1 j
  · exact KWCoupB097.Z096_eq_Ztab097_row4 h0 h1 j
  · exact KWCoupC097.Z096_eq_Ztab097_row5 h0 h1 j
  · exact KWCoupC097.Z096_eq_Ztab097_row6 h0 h1 j
  · exact KWCoupC097.Z096_eq_Ztab097_row7 h0 h1 j
  · exact KWCoupC097.Z096_eq_Ztab097_row8 h0 h1 j
  · exact KWCoupD097.Z096_eq_Ztab097_row9 h0 h1 j
  · exact KWCoupD097.Z096_eq_Ztab097_row10 h0 h1 j
  · exact KWCoupD097.Z096_eq_Ztab097_row11 h0 h1 j
  · exact KWCoupD097.Z096_eq_Ztab097_row12 h0 h1 j
  · exact KWCoupE097.Z096_eq_Ztab097_row13 h0 h1 j
  · exact KWCoupE097.Z096_eq_Ztab097_row14 h0 h1 j
  · exact KWCoupE097.Z096_eq_Ztab097_row15 h0 h1 j
  · exact KWCoupE097.Z096_eq_Ztab097_row16 h0 h1 j
  · exact KWCoupF097.Z096_eq_Ztab097_row17 h0 h1 j
  · exact KWCoupF097.Z096_eq_Ztab097_row18 h0 h1 j
  · exact KWCoupF097.Z096_eq_Ztab097_row19 h0 h1 j
  · exact KWCoupF097.Z096_eq_Ztab097_row20 h0 h1 j
  · exact KWCoupG097.Z096_eq_Ztab097_row21 h0 h1 j
  · exact KWCoupG097.Z096_eq_Ztab097_row22 h0 h1 j
  · exact KWCoupG097.Z096_eq_Ztab097_row23 h0 h1 j

end KWCoupAll097
