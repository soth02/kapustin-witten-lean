/-
Job `zero-raw-restrictions-020` (branch, scout-2), target Z0-DEC-R-Lean.

First fixed child: the nine ORDERED within-block entries of the `FI-A` family-I
restriction of the RAW derivative-defined physical matrix `KWPhysK2096.R096`
(no `+2G` shift), for every real `0 < h < 1`, together with the literal match of
those entries to the matrix portion of `KWFamilyI091.E` (`SeedData091`).

Columns (written014 STATEMENT section 1, block `FI-A`):
  c0 = e18,  c1 = e4 + e8,  c2 = -e10 + e14,  selector a = (z18,(z4+z8)/2,(-z10+z14)/2).
Entry (i,j) of the restriction is `B012 h c_i c_j` -- no Gram weight is inserted
here; the weights (1,2,2) are the Euclidean Gram of these same columns.

Every `R096` entry is taken through the ACCEPTED bridge
`KWPhysicalBridge098.R096_eq_Rtab098_all`.  No sign, positivity or physical claim.
-/
import RawBlocks016
import SeedData091

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWRawRestrictions020

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016

/-! ## 0.  The index `18`, absent from the accepted `ZeroRaw012` list. -/

noncomputable def jj18 : Fin 24 := ⟨18, by norm_num⟩

/-! ## 1.  The nine literal `R096` entries on the `FI-A` support that involve 18. -/

theorem Rent_18_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj18 jj18 = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_18_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj18 ii4 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_18_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj18 ii8 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_18_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj18 ii10 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_18_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj18 ii14 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_4_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 jj18 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_8_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 jj18 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_10_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 jj18 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_14_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 jj18 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

/-! ## 2.  The three `FI-A` columns, as literal `quad012` vectors. -/

noncomputable def cA0 : Fin 24 → ℝ := quad012 jj18 jj18 jj18 jj18 1 0 0 0
noncomputable def cA1 : Fin 24 → ℝ := quad012 ii4 ii8 ii10 ii14 1 1 0 0
noncomputable def cA2 : Fin 24 → ℝ := quad012 ii4 ii8 ii10 ii14 0 0 (-1) 1

/-! ## 3.  The nine ordered within-block entries of the `FI-A` restriction. -/

theorem entry_A_00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA0 = 2 * (1 - h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cA0, B012_quad_cross, Rent_18_18 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

theorem entry_A_01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA1 = -4 * h := by
  rw [cA0, cA1, B012_quad_cross, Rent_18_4 h h0 h1, Rent_18_8 h h0 h1,
    Rent_18_10 h h0 h1, Rent_18_14 h h0 h1]
  ring

theorem entry_A_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA1 cA0 = -4 * h := by
  rw [cA0, cA1, B012_quad_cross, Rent_4_18 h h0 h1, Rent_8_18 h h0 h1,
    Rent_10_18 h h0 h1, Rent_14_18 h h0 h1]
  ring

theorem entry_A_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA1 cA1 = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cA1, B012_quad_cross, Rent_4_4 h h0 h1, Rent_4_8 h h0 h1, Rent_8_4 h h0 h1,
    Rent_8_8 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Cleared form of the `(18,10)` table entry: one single power of `sq096 h`. -/
theorem Rc_18_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj18 ii10 = 2 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_18_10 h h0 h1]
  field_simp
  linear_combination (-(h ^ 4)) * hs

theorem Rc_18_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj18 ii14 = -(2 * sq096 h * (1 + h ^ 2)) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_18_14 h h0 h1]
  field_simp
  linear_combination (h ^ 4) * hs

theorem Rc_10_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 jj18 = 2 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_10_18 h h0 h1]
  field_simp
  linear_combination (-(h ^ 4)) * hs

theorem Rc_14_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 jj18 = -(2 * sq096 h * (1 + h ^ 2)) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_14_18 h h0 h1]
  field_simp
  linear_combination (h ^ 4) * hs

/-- `FI-A` entry (0,2): the NEGATIVE off-diagonal with a single square-root factor. -/
theorem entry_A_02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA2 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cA0, cA2, B012_quad_cross, Rent_18_4 h h0 h1, Rent_18_8 h h0 h1,
    Rc_18_10 h h0 h1, Rc_18_14 h h0 h1]
  field_simp
  ring

/-- `FI-A` entry (2,0): the same value in the transposed order. -/
theorem entry_A_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA2 cA0 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cA0, cA2, B012_quad_cross, Rent_4_18 h h0 h1, Rent_8_18 h h0 h1,
    Rc_10_18 h h0 h1, Rc_14_18 h h0 h1]
  field_simp
  ring

/-! ## 4.  Clause E: the certified entries matched to `KWFamilyI091.E` (SeedData091),
entry by entry, INCLUDING the negative sign and the square-root factor of `M02`. -/

theorem match_M00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA0 = KWFamilyI091.M00 h := by
  rw [entry_A_00 h h0 h1, KWFamilyI091.M00]

theorem match_M01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA1 = KWFamilyI091.M01 h := by
  rw [entry_A_01 h h0 h1, KWFamilyI091.M01]

theorem match_M10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA1 cA0 = KWFamilyI091.M01 h := by
  rw [entry_A_10 h h0 h1, KWFamilyI091.M01]

theorem match_M11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA1 cA1 = KWFamilyI091.M11 h := by
  rw [entry_A_11 h h0 h1, KWFamilyI091.M11]

theorem match_M02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA2 = KWFamilyI091.M02 h := by
  rw [entry_A_02 h h0 h1, KWFamilyI091.M02]; rfl

theorem match_M20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA2 cA0 = KWFamilyI091.M02 h := by
  rw [entry_A_20 h h0 h1, KWFamilyI091.M02]; rfl

/-- The certified six-entry conjunction, for arbitrary `0 < h < 1`. -/
theorem fia_partial_match (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA0 = KWFamilyI091.M00 h ∧ B012 h cA0 cA1 = KWFamilyI091.M01 h
      ∧ B012 h cA1 cA0 = KWFamilyI091.M01 h ∧ B012 h cA1 cA1 = KWFamilyI091.M11 h
      ∧ B012 h cA0 cA2 = KWFamilyI091.M02 h ∧ B012 h cA2 cA0 = KWFamilyI091.M02 h :=
  ⟨match_M00 h h0 h1, match_M01 h h0 h1, match_M10 h h0 h1, match_M11 h h0 h1,
    match_M02 h h0 h1, match_M20 h h0 h1⟩

end KWRawRestrictions020
