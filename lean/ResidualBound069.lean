/-
Packet 069 parent assembly: the UNIFORM residual bound on arbitrary original 48-vectors.

All 48 accepted 062 rows are now covered by a single constant `3200`, uniform in
`1/2 < h < 1` and in the arbitrary transformed vector `y`:

  * rows 0 and 17          -- accepted packet-068 `rowb068_0` / `rowb068_17`,
  * rows 2,3,4,5,12,14,26,27,28,29,36,38   -- lane A `KWRowsA069`,
  * rows 6,7,16,18,20,22,30,31,40,42,44,46 -- lane B `KWRowsB069`,
  * rows 19,21,23,41,43,45,47              -- lane C `KWRowsC069`,
  * rows 1,8,9,10,11,13,15,24,25,32,33,34,35,37,39 -- parent lane `KWRowsP069`.

These five index sets are pairwise disjoint and their union is all of `Fin 48`
(`fin48_forall062` below only elaborates if every index is supplied exactly once).
The conclusion is then the plan-069 target, obtained from the reviewed packet-068
reduction `residual_bound_of_row_bounds068`; no premise is weakened, `x` still ranges
over ALL original 48-vectors and `C` depends on neither `h` nor `x`.
-/
import RowsSixFirst069
import RowsSixSecond069
import RowsFour069
import RowsTwo069

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWResidual069

open KWMatrix062 KWCompact061 KWProjector054 KWGlobal068

/-- Every one of the 48 accepted rows obeys the SAME uniform bound `3200`. -/
theorem all_rows_bound069 (h : ℝ) (hh0 : 1/2 < h) (hh1 : h < 1) :
    ∀ (i : Fin 48) (y : Fin 48 → ℝ), |rowFun062 h i y| ≤ 3200 * ∑ j : Fin 48, |y j| :=
  fin48_forall062
    (P := fun i => ∀ y : Fin 48 → ℝ, |rowFun062 h i y| ≤ 3200 * ∑ j : Fin 48, |y j|)
    (KWGlobal068.rowb068_0 h hh0 hh1)
    (KWRowsP069.rowb069_1 h hh0 hh1)
    (KWRowsA069.rowb069_2 h hh0 hh1)
    (KWRowsA069.rowb069_3 h hh0 hh1)
    (KWRowsA069.rowb069_4 h hh0 hh1)
    (KWRowsA069.rowb069_5 h hh0 hh1)
    (KWRowsB069.rowb069_6 h hh0 hh1)
    (KWRowsB069.rowb069_7 h hh0 hh1)
    (KWRowsP069.rowb069_8 h hh0 hh1)
    (KWRowsP069.rowb069_9 h hh0 hh1)
    (KWRowsP069.rowb069_10 h hh0 hh1)
    (KWRowsP069.rowb069_11 h hh0 hh1)
    (KWRowsA069.rowb069_12 h hh0 hh1)
    (KWRowsP069.rowb069_13 h hh0 hh1)
    (KWRowsA069.rowb069_14 h hh0 hh1)
    (KWRowsP069.rowb069_15 h hh0 hh1)
    (KWRowsB069.rowb069_16 h hh0 hh1)
    (KWGlobal068.rowb068_17 h hh0 hh1)
    (KWRowsB069.rowb069_18 h hh0 hh1)
    (KWRowsC069.rowb069_19 h hh0 hh1)
    (KWRowsB069.rowb069_20 h hh0 hh1)
    (KWRowsC069.rowb069_21 h hh0 hh1)
    (KWRowsB069.rowb069_22 h hh0 hh1)
    (KWRowsC069.rowb069_23 h hh0 hh1)
    (KWRowsP069.rowb069_24 h hh0 hh1)
    (KWRowsP069.rowb069_25 h hh0 hh1)
    (KWRowsA069.rowb069_26 h hh0 hh1)
    (KWRowsA069.rowb069_27 h hh0 hh1)
    (KWRowsA069.rowb069_28 h hh0 hh1)
    (KWRowsA069.rowb069_29 h hh0 hh1)
    (KWRowsB069.rowb069_30 h hh0 hh1)
    (KWRowsB069.rowb069_31 h hh0 hh1)
    (KWRowsP069.rowb069_32 h hh0 hh1)
    (KWRowsP069.rowb069_33 h hh0 hh1)
    (KWRowsP069.rowb069_34 h hh0 hh1)
    (KWRowsP069.rowb069_35 h hh0 hh1)
    (KWRowsA069.rowb069_36 h hh0 hh1)
    (KWRowsP069.rowb069_37 h hh0 hh1)
    (KWRowsA069.rowb069_38 h hh0 hh1)
    (KWRowsP069.rowb069_39 h hh0 hh1)
    (KWRowsB069.rowb069_40 h hh0 hh1)
    (KWRowsC069.rowb069_41 h hh0 hh1)
    (KWRowsB069.rowb069_42 h hh0 hh1)
    (KWRowsC069.rowb069_43 h hh0 hh1)
    (KWRowsB069.rowb069_44 h hh0 hh1)
    (KWRowsC069.rowb069_45 h hh0 hh1)
    (KWRowsB069.rowb069_46 h hh0 hh1)
    (KWRowsC069.rowb069_47 h hh0 hh1)

/-- PLAN-069 REQUIRED SUPPLIER.  The complete residual quadratic expression is bounded by a
finite constant times the squared norm, uniformly for `1/2 < h < 1` and for every original
48-vector `x`.  The apparent `1/(h^2 * sCurve061 h ^ 2)` poles of the individual row
coefficients are removable and were cancelled exactly in the lane modules. -/
theorem residual_bound069 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 1/2 < h → h < 1 → ∀ x : Fin 48 → ℝ,
      |KWCompact061.residualForm061 h x| ≤ C * KWProjector054.sqNorm054 x :=
  residual_bound_of_row_bounds068 3200 (by norm_num)
    (fun h hh0 hh1 => all_rows_bound069 h hh0 hh1)

end KWResidual069

#print axioms KWResidual069.all_rows_bound069
#print axioms KWResidual069.residual_bound069
