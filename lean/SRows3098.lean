/- Packet 098, lane C -- the scalar `S` identity on the FROZEN tables, rows (12, 13, 14, 15).
   `-dXtab + Ytab(i,j) - Ytab(j,i) + Ztab = Stab`, a rational-function identity in
   independent `(h, s)` (verified exactly before formalisation).  All right-hand
   sides are PARSED from the frozen 097 tables. -/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWSRows3098

open KWPhysK2096

theorem sscal_row12 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (j : Fin 24) :
    -KWSparse097.dXtab097 h 12 j + KWSparse097.Ytab097 h 12 j
      - KWSparse097.Ytab097 h j 12 + KWSparse097.Ztab097 h 12 j
      = KWSparse097.Stab097 h 12 j := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hne : h ≠ 0 := ne_of_gt h0
  have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  fin_cases j
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (-(1 : ℝ) / h) - (-(1 : ℝ) / h) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(-h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 - (2 : ℝ) * h / Real.sqrt (1 - h ^ 2) + h / Real.sqrt (1 - h ^ 2) ^ 3) + (0) - (0) + (-h / Real.sqrt (1 - h ^ 2)) : ℝ) = (h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 + h / Real.sqrt (1 - h ^ 2) - h / Real.sqrt (1 - h ^ 2) ^ 3)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-((1 : ℝ)) + (-(1 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2) - ((1 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2) + ((1 : ℝ)) : ℝ) = (-(2 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (-(1 : ℝ) / h) - (-(1 : ℝ) / h) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)

theorem sscal_row13 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (j : Fin 24) :
    -KWSparse097.dXtab097 h 13 j + KWSparse097.Ytab097 h 13 j
      - KWSparse097.Ytab097 h j 13 + KWSparse097.Ztab097 h 13 j
      = KWSparse097.Stab097 h 13 j := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hne : h ≠ 0 := ne_of_gt h0
  have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  fin_cases j
  · show (-(0) + ((1 : ℝ) / h) - ((1 : ℝ) / h) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(-h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 - (2 : ℝ) * h / Real.sqrt (1 - h ^ 2) + h / Real.sqrt (1 - h ^ 2) ^ 3) + (0) - (0) + (-h / Real.sqrt (1 - h ^ 2)) : ℝ) = (h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 + h / Real.sqrt (1 - h ^ 2) - h / Real.sqrt (1 - h ^ 2) ^ 3)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (h / Real.sqrt (1 - h ^ 2) + (1 : ℝ) / (h * Real.sqrt (1 - h ^ 2))) - (h / Real.sqrt (1 - h ^ 2) + (1 : ℝ) / (h * Real.sqrt (1 - h ^ 2))) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-((1 : ℝ)) + (-(1 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2) - ((1 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2) + ((1 : ℝ)) : ℝ) = (-(2 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (-(1 : ℝ)) - ((1 : ℝ)) + (0) : ℝ) = (-(2 : ℝ))
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)

theorem sscal_row14 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (j : Fin 24) :
    -KWSparse097.dXtab097 h 14 j + KWSparse097.Ytab097 h 14 j
      - KWSparse097.Ytab097 h j 14 + KWSparse097.Ztab097 h 14 j
      = KWSparse097.Stab097 h 14 j := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hne : h ≠ 0 := ne_of_gt h0
  have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  fin_cases j
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(-h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 - (2 : ℝ) * h / Real.sqrt (1 - h ^ 2) + h / Real.sqrt (1 - h ^ 2) ^ 3) + (0) - (0) + (-h / Real.sqrt (1 - h ^ 2)) : ℝ) = (h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 + h / Real.sqrt (1 - h ^ 2) - h / Real.sqrt (1 - h ^ 2) ^ 3)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (-h / Real.sqrt (1 - h ^ 2) - (1 : ℝ) / (h * Real.sqrt (1 - h ^ 2))) - (-h / Real.sqrt (1 - h ^ 2) - (1 : ℝ) / (h * Real.sqrt (1 - h ^ 2))) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-((1 : ℝ)) + (-(1 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2) - ((1 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2) + ((1 : ℝ)) : ℝ) = (-(2 : ℝ) / Real.sqrt (1 - h ^ 2) ^ 2)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + ((1 : ℝ)) - (-(1 : ℝ)) + (0) : ℝ) = ((2 : ℝ))
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + ((1 : ℝ) / h) - ((1 : ℝ) / h) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)

theorem sscal_row15 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (j : Fin 24) :
    -KWSparse097.dXtab097 h 15 j + KWSparse097.Ytab097 h 15 j
      - KWSparse097.Ytab097 h j 15 + KWSparse097.Ztab097 h 15 j
      = KWSparse097.Stab097 h 15 j := by
  have hp : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hne : h ≠ 0 := ne_of_gt h0
  have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
  fin_cases j
  · show (-(h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 + (2 : ℝ) * h / Real.sqrt (1 - h ^ 2) - h / Real.sqrt (1 - h ^ 2) ^ 3) + (0) - (0) + (h / Real.sqrt (1 - h ^ 2)) : ℝ) = (-h ^ 3 / Real.sqrt (1 - h ^ 2) ^ 3 - h / Real.sqrt (1 - h ^ 2) + h / Real.sqrt (1 - h ^ 2) ^ 3)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (-(1 : ℝ) / h) - (-(1 : ℝ) / h) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (-(1 : ℝ) / h) - (-(1 : ℝ) / h) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(-(1 : ℝ)) + (0) - (0) + (-(1 : ℝ)) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)
  · show (-(0) + (0) - (0) + (0) : ℝ) = (0)
    first
      | ring1
      | (field_simp; try ring1)
      | (field_simp; ring_nf; try ring1)

end KWSRows3098
