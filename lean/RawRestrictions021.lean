/-
Job `zero-restriction-normalization-repair-021` (branch, scout-2), target Z0-DEC-R-Lean.

REPAIR of the accepted `zero-raw-restrictions-020` partial: that packet delivered
six of the nine ordered `FI-A` within-block entries and six `SeedData091` matches.
This module supplies the THREE missing `FI-A` entries `(1,2)`, `(2,1)`, `(2,2)`
and the two missing literal `E091` matches `M12`, `M22`, hence the FIRST COMPLETE
family-I `E` normalization match for the `FI-A` block.

Mechanism (frozen plan): explicit certificate reduction.  Every `R096` entry that
carries a negative power of `sq096 h` is first CLEARED to a single explicit
`h`-power / `sq096 h`-power shape, by the polynomial certificate
`remainder = (sq096 h ^ 2 - (1 - h ^ 2)) * cert` discharged by `linear_combination`.
Each within-block entry is then a plain rational identity in the cleared atoms.

Columns (written014 STATEMENT section 1, block `FI-A`):
  c0 = e18,  c1 = e4 + e8,  c2 = -e10 + e14.
Entry (i,j) is `B012 h c_i c_j`; the Gram weights (1,2,2) are the Euclidean Gram
of these same columns and are supplied separately (`gram_A_*`).

Every `R096` entry is taken through the ACCEPTED bridge
`KWPhysicalBridge098.R096_eq_Rtab098_all`.  No sign, positivity or physical claim.
-/
import RawRestrictions020

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWRestrictions021

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016 KWRawRestrictions020

/-! ## 1.  The eight literal `R096` table entries on the `FI-A` (1,2) support. -/

theorem Rent_4_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii10 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_4_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii14 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h
      + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_8_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii10 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h
      - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_8_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii14 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_10_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_10_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii8 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h
      - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_14_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii4 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h
      + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_14_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

/-! ## 2.  The four diagonal-support table entries for entry `(2,2)`. -/

theorem Rent_10_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii10 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ)
      + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_14_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii14 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ)
      + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_10_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii14 = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Rent_14_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii10 = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

/-! ## 3.  CLEARED forms: explicit certificate reduction by `sq096 h ^ 2 = 1 - h ^ 2`.

Each certificate below is the exact polynomial quotient of the cleared remainder
by `sq096 h ^ 2 - (1 - h ^ 2)`; none of them is a guessed multiplier. -/

theorem Rc_4_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii4 ii10 = 0 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_4_10 h h0 h1]
  field_simp
  linear_combination (-h * sq096 h ^ 4) * hs

theorem Rc_8_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii8 ii14 = 0 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_8_14 h h0 h1]
  field_simp
  linear_combination (h * sq096 h ^ 4) * hs

theorem Rc_4_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii14 = -4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_4_14 h h0 h1]
  field_simp
  linear_combination ((h + 2 * h ^ 3) * sq096 h) * hs

theorem Rc_14_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii4 = -4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_14_4 h h0 h1]
  field_simp
  linear_combination ((h + 2 * h ^ 3) * sq096 h) * hs

theorem Rc_8_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii10 = 4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_8_10 h h0 h1]
  field_simp
  linear_combination (-((h + 2 * h ^ 3) * sq096 h)) * hs

theorem Rc_10_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii8 = 4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Rent_10_8 h h0 h1]
  field_simp
  linear_combination (-((h + 2 * h ^ 3) * sq096 h)) * hs

/-! ## 4.  The three missing ordered `FI-A` within-block entries. -/

/-- `FI-A` entry (1,2): the off-diagonal `-8 h s`. -/
theorem entry_A_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA1 cA2 = -8 * h * sq096 h := by
  rw [cA1, cA2, B012_quad_cross, Rc_4_10 h h0 h1, Rc_4_14 h h0 h1,
    Rc_8_10 h h0 h1, Rc_8_14 h h0 h1]
  ring

/-- `FI-A` entry (2,1): the same value in the transposed order. -/
theorem entry_A_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA2 cA1 = -8 * h * sq096 h := by
  rw [cA1, cA2, B012_quad_cross, Rent_10_4 h h0 h1, Rc_10_8 h h0 h1,
    Rc_14_4 h h0 h1, Rent_14_8 h h0 h1]
  ring

/-- `FI-A` entry (2,2): the diagonal with the `1 - h ^ 2` pole. -/
theorem entry_A_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA2 cA2 = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  rw [cA2, B012_quad_cross, Rent_10_10 h h0 h1, Rent_10_14 h h0 h1,
    Rent_14_10 h h0 h1, Rent_14_14 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-! ## 5.  The two missing literal `KWFamilyI091.E` matches. -/

theorem match_M12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA1 cA2 = KWFamilyI091.M12 h := by
  rw [entry_A_12 h h0 h1, KWFamilyI091.M12]; rfl

theorem match_M21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA2 cA1 = KWFamilyI091.M12 h := by
  rw [entry_A_21 h h0 h1, KWFamilyI091.M12]; rfl

theorem match_M22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA2 cA2 = KWFamilyI091.M22 h := by
  rw [entry_A_22 h h0 h1, KWFamilyI091.M22]

/-! ## 6.  The FIRST COMPLETE family-I `E` normalization match: all NINE ordered
`FI-A` entries against the literal `SeedData091` matrix portion. -/

theorem fia_full_match (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cA0 cA0 = KWFamilyI091.M00 h ∧ B012 h cA0 cA1 = KWFamilyI091.M01 h
      ∧ B012 h cA1 cA0 = KWFamilyI091.M01 h ∧ B012 h cA1 cA1 = KWFamilyI091.M11 h
      ∧ B012 h cA0 cA2 = KWFamilyI091.M02 h ∧ B012 h cA2 cA0 = KWFamilyI091.M02 h
      ∧ B012 h cA1 cA2 = KWFamilyI091.M12 h ∧ B012 h cA2 cA1 = KWFamilyI091.M12 h
      ∧ B012 h cA2 cA2 = KWFamilyI091.M22 h :=
  ⟨match_M00 h h0 h1, match_M01 h h0 h1, match_M10 h h0 h1, match_M11 h h0 h1,
    match_M02 h h0 h1, match_M20 h h0 h1, match_M12 h h0 h1, match_M21 h h0 h1,
    match_M22 h h0 h1⟩

end KWRestrictions021
