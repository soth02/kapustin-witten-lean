/-
Job `zero-restriction-normalization-repair-021`, target Z0-DEC-R-Lean, part 2.

The SECOND family-I block `FI-B` and its complete literal `KWFamilyI091.E`
normalization match.  Together with `RawRestrictions021` this supplies BOTH
family-I `E` matches required by the frozen plan: `FI-A` and `FI-B` give the
IDENTICAL matrix `M`, entry by entry, for arbitrary `0 < h < 1`.

Columns (written014 STATEMENT section 1, block `FI-B`):
  c0 = -e15,  c1 = e5 - e7,  c2 = -e11 - e13,
  selector b = (-z15, (z5 - z7)/2, (-z11 - z13)/2).

Note the signs: `FI-B`'s columns carry the doubled-column halves with the
OPPOSITE sign pattern of `FI-A`, and the match is a genuine recomputation from
the raw table, not a symmetry appeal to `FI-A`.

Same mechanism: explicit certificate reduction of each cleared `R096` entry by
`sq096 h ^ 2 = 1 - h ^ 2`, then a plain rational identity per within-block entry.
-/
import RawRestrictions021

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWFamilyIB021

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016 KWRawRestrictions020 KWRestrictions021

/-- Index `15`, absent from the accepted `ZeroRaw012` list (as `18` was). -/
noncomputable def jj15 : Fin 24 := ⟨15, by norm_num⟩

/-! ## 1.  Literal `R096` table entries on the `FI-B` support. -/

theorem Bent_15_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj15 jj15 = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ)
      + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_15_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj15 ii5 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_15_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj15 ii7 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_5_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 jj15 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_7_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 jj15 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii5 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ)
      + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_7_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii7 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ)
      + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_5_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii7 = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_7_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii5 = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_11_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii11 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ)
      + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_13_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii13 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ)
      + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_11_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii13 = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_13_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii11 = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_5_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii11 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_7_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii13 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_5_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii13 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h
      - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_13_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii5 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h
      - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_7_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii11 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h
      + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_11_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii7 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h
      + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_11_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii11 ii5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_13_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii13 ii7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_15_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj15 ii11 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h
      - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_15_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj15 ii13 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h
      - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_11_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 jj15 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h
      - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem Bent_13_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 jj15 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h
      - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

/-! ## 2.  Cleared forms with their exact polynomial certificates. -/

theorem Bc_5_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii5 ii11 = 0 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_5_11 h h0 h1]; field_simp; linear_combination (-h * sq096 h ^ 4) * hs

theorem Bc_7_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii7 ii13 = 0 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_7_13 h h0 h1]; field_simp; linear_combination (h * sq096 h ^ 4) * hs

theorem Bc_5_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii13 = 4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_5_13 h h0 h1]; field_simp
  linear_combination (-((h + 2 * h ^ 3) * sq096 h)) * hs

theorem Bc_13_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii5 = 4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_13_5 h h0 h1]; field_simp
  linear_combination (-((h + 2 * h ^ 3) * sq096 h)) * hs

theorem Bc_7_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii11 = -4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_7_11 h h0 h1]; field_simp
  linear_combination ((h + 2 * h ^ 3) * sq096 h) * hs

theorem Bc_11_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii7 = -4 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_11_7 h h0 h1]; field_simp
  linear_combination ((h + 2 * h ^ 3) * sq096 h) * hs

theorem Bc_15_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj15 ii11 = -(2 * sq096 h * (1 + h ^ 2)) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_15_11 h h0 h1]; field_simp; linear_combination (h ^ 4) * hs

theorem Bc_15_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h jj15 ii13 = -(2 * sq096 h * (1 + h ^ 2)) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_15_13 h h0 h1]; field_simp; linear_combination (h ^ 4) * hs

theorem Bc_11_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 jj15 = -(2 * sq096 h * (1 + h ^ 2)) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_11_15 h h0 h1]; field_simp; linear_combination (h ^ 4) * hs

theorem Bc_13_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 jj15 = -(2 * sq096 h * (1 + h ^ 2)) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [Bent_13_15 h h0 h1]; field_simp; linear_combination (h ^ 4) * hs

/-! ## 3.  The three `FI-B` columns, as literal `quad012` vectors. -/

noncomputable def cB0 : Fin 24 → ℝ := quad012 jj15 jj15 jj15 jj15 (-1) 0 0 0
noncomputable def cB1 : Fin 24 → ℝ := quad012 ii5 ii7 ii11 ii13 1 (-1) 0 0
noncomputable def cB2 : Fin 24 → ℝ := quad012 ii5 ii7 ii11 ii13 0 0 (-1) (-1)

/-! ## 4.  All NINE ordered `FI-B` within-block entries. -/

theorem entry_B_00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB0 cB0 = 2 * (1 - h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cB0, B012_quad_cross, Bent_15_15 h h0 h1, sq096_sq h0 h1]
  field_simp; ring

theorem entry_B_01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB0 cB1 = -4 * h := by
  rw [cB0, cB1, B012_quad_cross, Bent_15_5 h h0 h1, Bent_15_7 h h0 h1,
    Bc_15_11 h h0 h1, Bc_15_13 h h0 h1]
  ring

theorem entry_B_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB1 cB0 = -4 * h := by
  rw [cB0, cB1, B012_quad_cross, Bent_5_15 h h0 h1, Bent_7_15 h h0 h1,
    Bc_11_15 h h0 h1, Bc_13_15 h h0 h1]
  ring

theorem entry_B_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB1 cB1 = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cB1, B012_quad_cross, Bent_5_5 h h0 h1, Bent_5_7 h h0 h1, Bent_7_5 h h0 h1,
    Bent_7_7 h h0 h1, sq096_sq h0 h1]
  field_simp; ring

theorem entry_B_02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB0 cB2 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cB0, cB2, B012_quad_cross, Bent_15_5 h h0 h1, Bent_15_7 h h0 h1,
    Bc_15_11 h h0 h1, Bc_15_13 h h0 h1]
  field_simp; ring

theorem entry_B_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB2 cB0 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [cB0, cB2, B012_quad_cross, Bent_5_15 h h0 h1, Bent_7_15 h h0 h1,
    Bc_11_15 h h0 h1, Bc_13_15 h h0 h1]
  field_simp; ring

theorem entry_B_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB1 cB2 = -8 * h * sq096 h := by
  rw [cB1, cB2, B012_quad_cross, Bc_5_11 h h0 h1, Bc_5_13 h h0 h1,
    Bc_7_11 h h0 h1, Bc_7_13 h h0 h1]
  ring

theorem entry_B_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB2 cB1 = -8 * h * sq096 h := by
  rw [cB1, cB2, B012_quad_cross, Bent_11_5 h h0 h1, Bc_11_7 h h0 h1,
    Bc_13_5 h h0 h1, Bent_13_7 h h0 h1]
  ring

theorem entry_B_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB2 cB2 = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hp : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  rw [cB2, B012_quad_cross, Bent_11_11 h h0 h1, Bent_11_13 h h0 h1,
    Bent_13_11 h h0 h1, Bent_13_13 h h0 h1, sq096_sq h0 h1]
  field_simp; ring

/-! ## 5.  The SECOND complete family-I `E` normalization match. -/

theorem matchB_M00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB0 cB0 = KWFamilyI091.M00 h := by
  rw [entry_B_00 h h0 h1, KWFamilyI091.M00]

theorem matchB_M01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB0 cB1 = KWFamilyI091.M01 h := by
  rw [entry_B_01 h h0 h1, KWFamilyI091.M01]

theorem matchB_M10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB1 cB0 = KWFamilyI091.M01 h := by
  rw [entry_B_10 h h0 h1, KWFamilyI091.M01]

theorem matchB_M11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB1 cB1 = KWFamilyI091.M11 h := by
  rw [entry_B_11 h h0 h1, KWFamilyI091.M11]

theorem matchB_M02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB0 cB2 = KWFamilyI091.M02 h := by
  rw [entry_B_02 h h0 h1, KWFamilyI091.M02]; rfl

theorem matchB_M20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB2 cB0 = KWFamilyI091.M02 h := by
  rw [entry_B_20 h h0 h1, KWFamilyI091.M02]; rfl

theorem matchB_M12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB1 cB2 = KWFamilyI091.M12 h := by
  rw [entry_B_12 h h0 h1, KWFamilyI091.M12]; rfl

theorem matchB_M21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB2 cB1 = KWFamilyI091.M12 h := by
  rw [entry_B_21 h h0 h1, KWFamilyI091.M12]; rfl

theorem matchB_M22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB2 cB2 = KWFamilyI091.M22 h := by
  rw [entry_B_22 h h0 h1, KWFamilyI091.M22]

/-- The complete `FI-B` family-I `E` normalization match, all nine ordered
entries, for arbitrary `0 < h < 1`. -/
theorem fib_full_match (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h cB0 cB0 = KWFamilyI091.M00 h ∧ B012 h cB0 cB1 = KWFamilyI091.M01 h
      ∧ B012 h cB1 cB0 = KWFamilyI091.M01 h ∧ B012 h cB1 cB1 = KWFamilyI091.M11 h
      ∧ B012 h cB0 cB2 = KWFamilyI091.M02 h ∧ B012 h cB2 cB0 = KWFamilyI091.M02 h
      ∧ B012 h cB1 cB2 = KWFamilyI091.M12 h ∧ B012 h cB2 cB1 = KWFamilyI091.M12 h
      ∧ B012 h cB2 cB2 = KWFamilyI091.M22 h :=
  ⟨matchB_M00 h h0 h1, matchB_M01 h h0 h1, matchB_M10 h h0 h1, matchB_M11 h h0 h1,
    matchB_M02 h h0 h1, matchB_M20 h h0 h1, matchB_M12 h h0 h1, matchB_M21 h h0 h1,
    matchB_M22 h h0 h1⟩

/-- **BOTH** family-I `E` normalization matches, `FI-A` and `FI-B`, together. -/
theorem familyI_both_E_matches (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    (B012 h cA0 cA0 = KWFamilyI091.M00 h ∧ B012 h cA0 cA1 = KWFamilyI091.M01 h
      ∧ B012 h cA1 cA0 = KWFamilyI091.M01 h ∧ B012 h cA1 cA1 = KWFamilyI091.M11 h
      ∧ B012 h cA0 cA2 = KWFamilyI091.M02 h ∧ B012 h cA2 cA0 = KWFamilyI091.M02 h
      ∧ B012 h cA1 cA2 = KWFamilyI091.M12 h ∧ B012 h cA2 cA1 = KWFamilyI091.M12 h
      ∧ B012 h cA2 cA2 = KWFamilyI091.M22 h)
    ∧ (B012 h cB0 cB0 = KWFamilyI091.M00 h ∧ B012 h cB0 cB1 = KWFamilyI091.M01 h
      ∧ B012 h cB1 cB0 = KWFamilyI091.M01 h ∧ B012 h cB1 cB1 = KWFamilyI091.M11 h
      ∧ B012 h cB0 cB2 = KWFamilyI091.M02 h ∧ B012 h cB2 cB0 = KWFamilyI091.M02 h
      ∧ B012 h cB1 cB2 = KWFamilyI091.M12 h ∧ B012 h cB2 cB1 = KWFamilyI091.M12 h
      ∧ B012 h cB2 cB2 = KWFamilyI091.M22 h) :=
  ⟨fia_full_match h h0 h1, fib_full_match h h0 h1⟩

end KWFamilyIB021
