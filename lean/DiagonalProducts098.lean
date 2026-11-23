import SourceCheck096
/- Packet 098, lane A -- universal dispatch for the ACTUAL B and H product
correspondences.  Row suppliers are the 48 generated single-row modules. -/
import BRow0098
import BRow1098
import BRow2098
import BRow3098
import BRow4098
import BRow5098
import BRow6098
import BRow7098
import BRow8098
import BRow9098
import BRow10098
import BRow11098
import BRow12098
import BRow13098
import BRow14098
import BRow15098
import BRow16098
import BRow17098
import BRow18098
import BRow19098
import BRow20098
import BRow21098
import BRow22098
import BRow23098
import HRow0098
import HRow1098
import HRow2098
import HRow3098
import HRow4098
import HRow5098
import HRow6098
import HRow7098
import HRow8098
import HRow9098
import HRow10098
import HRow11098
import HRow12098
import HRow13098
import HRow14098
import HRow15098
import HRow16098
import HRow17098
import HRow18098
import HRow19098
import HRow20098
import HRow21098
import HRow22098
import HRow23098

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWDiagAll098

open KWPhysK2096 KWSparse097

/-- **Lane A universal B product identity**, every interior height, every pair. -/
theorem B096_eq_Btab097 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (i j : Fin 24) :
    B096 t i j = Btab097 t i j := by
  fin_cases i
  · exact KWBRow098_0.B096_eq_Btab097_row0 h0 h1 j
  · exact KWBRow098_1.B096_eq_Btab097_row1 h0 h1 j
  · exact KWBRow098_2.B096_eq_Btab097_row2 h0 h1 j
  · exact KWBRow098_3.B096_eq_Btab097_row3 h0 h1 j
  · exact KWBRow098_4.B096_eq_Btab097_row4 h0 h1 j
  · exact KWBRow098_5.B096_eq_Btab097_row5 h0 h1 j
  · exact KWBRow098_6.B096_eq_Btab097_row6 h0 h1 j
  · exact KWBRow098_7.B096_eq_Btab097_row7 h0 h1 j
  · exact KWBRow098_8.B096_eq_Btab097_row8 h0 h1 j
  · exact KWBRow098_9.B096_eq_Btab097_row9 h0 h1 j
  · exact KWBRow098_10.B096_eq_Btab097_row10 h0 h1 j
  · exact KWBRow098_11.B096_eq_Btab097_row11 h0 h1 j
  · exact KWBRow098_12.B096_eq_Btab097_row12 h0 h1 j
  · exact KWBRow098_13.B096_eq_Btab097_row13 h0 h1 j
  · exact KWBRow098_14.B096_eq_Btab097_row14 h0 h1 j
  · exact KWBRow098_15.B096_eq_Btab097_row15 h0 h1 j
  · exact KWBRow098_16.B096_eq_Btab097_row16 h0 h1 j
  · exact KWBRow098_17.B096_eq_Btab097_row17 h0 h1 j
  · exact KWBRow098_18.B096_eq_Btab097_row18 h0 h1 j
  · exact KWBRow098_19.B096_eq_Btab097_row19 h0 h1 j
  · exact KWBRow098_20.B096_eq_Btab097_row20 h0 h1 j
  · exact KWBRow098_21.B096_eq_Btab097_row21 h0 h1 j
  · exact KWBRow098_22.B096_eq_Btab097_row22 h0 h1 j
  · exact KWBRow098_23.B096_eq_Btab097_row23 h0 h1 j

/-- **Lane A universal H product identity**, every interior height, every pair. -/
theorem H096_eq_Htab097 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (i j : Fin 24) :
    H096 t i j = Htab097 t i j := by
  fin_cases i
  · exact KWHRow098_0.H096_eq_Htab097_row0 h0 h1 j
  · exact KWHRow098_1.H096_eq_Htab097_row1 h0 h1 j
  · exact KWHRow098_2.H096_eq_Htab097_row2 h0 h1 j
  · exact KWHRow098_3.H096_eq_Htab097_row3 h0 h1 j
  · exact KWHRow098_4.H096_eq_Htab097_row4 h0 h1 j
  · exact KWHRow098_5.H096_eq_Htab097_row5 h0 h1 j
  · exact KWHRow098_6.H096_eq_Htab097_row6 h0 h1 j
  · exact KWHRow098_7.H096_eq_Htab097_row7 h0 h1 j
  · exact KWHRow098_8.H096_eq_Htab097_row8 h0 h1 j
  · exact KWHRow098_9.H096_eq_Htab097_row9 h0 h1 j
  · exact KWHRow098_10.H096_eq_Htab097_row10 h0 h1 j
  · exact KWHRow098_11.H096_eq_Htab097_row11 h0 h1 j
  · exact KWHRow098_12.H096_eq_Htab097_row12 h0 h1 j
  · exact KWHRow098_13.H096_eq_Htab097_row13 h0 h1 j
  · exact KWHRow098_14.H096_eq_Htab097_row14 h0 h1 j
  · exact KWHRow098_15.H096_eq_Htab097_row15 h0 h1 j
  · exact KWHRow098_16.H096_eq_Htab097_row16 h0 h1 j
  · exact KWHRow098_17.H096_eq_Htab097_row17 h0 h1 j
  · exact KWHRow098_18.H096_eq_Htab097_row18 h0 h1 j
  · exact KWHRow098_19.H096_eq_Htab097_row19 h0 h1 j
  · exact KWHRow098_20.H096_eq_Htab097_row20 h0 h1 j
  · exact KWHRow098_21.H096_eq_Htab097_row21 h0 h1 j
  · exact KWHRow098_22.H096_eq_Htab097_row22 h0 h1 j
  · exact KWHRow098_23.H096_eq_Htab097_row23 h0 h1 j

/-- Parent-facing form of the B identity (neighbourhood hypothesis shape). -/
theorem B096_eq_Btab097_forall :
    ∀ t : ℝ, 0 < t → t < 1 → ∀ i j : Fin 24, B096 t i j = Btab097 t i j :=
  fun _ h0 h1 i j => B096_eq_Btab097 h0 h1 i j

end KWDiagAll098
