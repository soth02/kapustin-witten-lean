/- Packet 100, lane B -- the FROZEN sparse `S` table is exactly antisymmetric.

`Stab097N` is the frozen 097 sparse table for the actual physical mode-two
coupling block.  Every one of its 52 nonzero entries has its mirror present with
the opposite sign, and the diagonal is empty, so `Stab097 h i j = - Stab097 h j i`
holds as an identity of rational functions in `(h, s)` -- the radius is never
used.  The row lemmas below are PARSED from the frozen table (24 rows x 24
columns); each leaf is discharged by one of the seven mirror shapes. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWSkewRows100

open KWPhysK2096 KWSparse097

/-! ### The seven mirror shapes of the frozen table -/
theorem skw0 (h : ℝ) : ((0 : ℝ)) = -((0 : ℝ)) := by ring
theorem skw1 (h : ℝ) : (h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3) = -(-h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3) := by ring
theorem skw2 (h : ℝ) : (-(2 : ℝ) / sq096 h ^ 2) = -((2 : ℝ) / sq096 h ^ 2) := by ring
theorem skw3 (h : ℝ) : (-(2 : ℝ)) = -((2 : ℝ)) := by ring
theorem skw4 (h : ℝ) : ((2 : ℝ)) = -(-(2 : ℝ)) := by ring
theorem skw5 (h : ℝ) : (-h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3) = -(h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3) := by ring
theorem skw6 (h : ℝ) : ((2 : ℝ) / sq096 h ^ 2) = -(-(2 : ℝ) / sq096 h ^ 2) := by ring

/-! ### The 24 rows -/
theorem skew_row0 (h : ℝ) (j : Fin 24) :
    Stab097 h 0 j = - Stab097 h j 0 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw2 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row1 (h : ℝ) (j : Fin 24) :
    Stab097 h 1 j = - Stab097 h j 1 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw2 h
  · exact skw0 h

theorem skew_row2 (h : ℝ) (j : Fin 24) :
    Stab097 h 2 j = - Stab097 h j 2 := by
  fin_cases j
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw2 h

theorem skew_row3 (h : ℝ) (j : Fin 24) :
    Stab097 h 3 j = - Stab097 h j 3 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row4 (h : ℝ) (j : Fin 24) :
    Stab097 h 4 j = - Stab097 h j 4 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row5 (h : ℝ) (j : Fin 24) :
    Stab097 h 5 j = - Stab097 h j 5 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row6 (h : ℝ) (j : Fin 24) :
    Stab097 h 6 j = - Stab097 h j 6 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row7 (h : ℝ) (j : Fin 24) :
    Stab097 h 7 j = - Stab097 h j 7 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row8 (h : ℝ) (j : Fin 24) :
    Stab097 h 8 j = - Stab097 h j 8 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row9 (h : ℝ) (j : Fin 24) :
    Stab097 h 9 j = - Stab097 h j 9 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw6 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row10 (h : ℝ) (j : Fin 24) :
    Stab097 h 10 j = - Stab097 h j 10 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h
  · exact skw0 h
  · exact skw6 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row11 (h : ℝ) (j : Fin 24) :
    Stab097 h 11 j = - Stab097 h j 11 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw6 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row12 (h : ℝ) (j : Fin 24) :
    Stab097 h 12 j = - Stab097 h j 12 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw2 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row13 (h : ℝ) (j : Fin 24) :
    Stab097 h 13 j = - Stab097 h j 13 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw2 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row14 (h : ℝ) (j : Fin 24) :
    Stab097 h 14 j = - Stab097 h j 14 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw2 h
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row15 (h : ℝ) (j : Fin 24) :
    Stab097 h 15 j = - Stab097 h j 15 := by
  fin_cases j
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row16 (h : ℝ) (j : Fin 24) :
    Stab097 h 16 j = - Stab097 h j 16 := by
  fin_cases j
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row17 (h : ℝ) (j : Fin 24) :
    Stab097 h 17 j = - Stab097 h j 17 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row18 (h : ℝ) (j : Fin 24) :
    Stab097 h 18 j = - Stab097 h j 18 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row19 (h : ℝ) (j : Fin 24) :
    Stab097 h 19 j = - Stab097 h j 19 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h
  · exact skw0 h
  · exact skw5 h
  · exact skw0 h

theorem skew_row20 (h : ℝ) (j : Fin 24) :
    Stab097 h 20 j = - Stab097 h j 20 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw5 h

theorem skew_row21 (h : ℝ) (j : Fin 24) :
    Stab097 h 21 j = - Stab097 h j 21 := by
  fin_cases j
  · exact skw6 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h

theorem skew_row22 (h : ℝ) (j : Fin 24) :
    Stab097 h 22 j = - Stab097 h j 22 := by
  fin_cases j
  · exact skw0 h
  · exact skw6 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw3 h

theorem skew_row23 (h : ℝ) (j : Fin 24) :
    Stab097 h 23 j = - Stab097 h j 23 := by
  fin_cases j
  · exact skw0 h
  · exact skw0 h
  · exact skw6 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw0 h
  · exact skw1 h
  · exact skw0 h
  · exact skw4 h
  · exact skw0 h

end KWSkewRows100
