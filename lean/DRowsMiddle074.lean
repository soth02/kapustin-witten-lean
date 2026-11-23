/-
Packet 074 lane B -- the eight `D` rows 8..15 of the exact `DMap073` clause.

Every row is proved against the frozen `KWRows074.RHS074` restatement through the
generic `rowLift074` / `rowLie074` expansions: no `formIdx` unfolding, no sampled
height, no assumed coefficient premise.  Row 4 is REUSED from the frozen interface.
-/
import RowsInterface074

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWLaneB074

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWRows074
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

theorem dRow08074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 8 := by
  refine row_of_split074 h s x 8 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (s) * x 1 + (s / (h)) * x 9 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 19 + ((-1 : ℝ) / (s)) * x 23
    = s⁻¹ * ((-1) * x 23 + 0 * 0 + 0 * 0 + 0 * (-x 14) + 0 * x 11 + 0 * 0 + 0 * 0 + 0 * (-x 2)) + h⁻¹ * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + (-1) * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21) + s * ((0 * (0 * x 1 - 1 * x 0) + 0 * (0 * x 4 - 1 * x 3) + 0 * (0 * x 7 - 1 * x 6) + (-1) * (0 * x 10 - 1 * x 9) + 0 * (0 * x 13 - 1 * x 12) + 0 * (0 * x 16 - 1 * x 15) + 0 * (0 * x 19 - 1 * x 18) + 0 * (0 * x 22 - 1 * x 21)) + (0 * (0 * x 1 - 0 * x 0) + 0 * (0 * x 4 - 0 * x 3) + 0 * (0 * x 7 - 0 * x 6) + 0 * (0 * x 10 - 0 * x 9) + 1 * (0 * x 13 - 0 * x 12) + 0 * (0 * x 16 - 0 * x 15) + 0 * (0 * x 19 - 0 * x 18) + 0 * (0 * x 22 - 0 * x 21)))) + (-(s * ((-1) * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21))) + h * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + (-1) * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRow09074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 9 := by
  refine row_of_split074 h s x 9 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (s / (h)) * x 4 + (s / (h)) * x 8
    = s⁻¹ * (0 * x 21 + 0 * 0 + 0 * 0 + 0 * (-x 12) + 0 * x 9 + (-1) * 0 + 0 * 0 + 0 * (-x 0)) + h⁻¹ * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + (-1) * (0 * x 23 - 0 * x 22) + s * ((0 * (1 * x 2 - 0 * x 1) + 0 * (1 * x 5 - 0 * x 4) + 1 * (1 * x 8 - 0 * x 7) + 0 * (1 * x 11 - 0 * x 10) + 0 * (1 * x 14 - 0 * x 13) + 0 * (1 * x 17 - 0 * x 16) + 0 * (1 * x 20 - 0 * x 19) + 0 * (1 * x 23 - 0 * x 22)) + (0 * (0 * x 2 - 1 * x 1) + (-1) * (0 * x 5 - 1 * x 4) + 0 * (0 * x 8 - 1 * x 7) + 0 * (0 * x 11 - 1 * x 10) + 0 * (0 * x 14 - 1 * x 13) + 0 * (0 * x 17 - 1 * x 16) + 0 * (0 * x 20 - 1 * x 19) + 0 * (0 * x 23 - 1 * x 22)))) + (-(s * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + (-1) * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22))) + h * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + (-1) * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRow10074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 10 := by
  refine row_of_split074 h s x 10 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s) / (h)) * x 3 + (-(s)) * x 17 + (((1 : ℝ) + h ^ 2) / (h)) * x 23
    = s⁻¹ * (0 * x 22 + 0 * 0 + 0 * 0 + 0 * (-x 13) + 0 * x 10 + (-1) * 0 + 0 * 0 + 0 * (-x 1)) + h⁻¹ * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + (-1) * (0 * x 21 - 1 * x 23) + s * ((0 * (0 * x 0 - 0 * x 2) + 0 * (0 * x 3 - 0 * x 5) + 1 * (0 * x 6 - 0 * x 8) + 0 * (0 * x 9 - 0 * x 11) + 0 * (0 * x 12 - 0 * x 14) + 0 * (0 * x 15 - 0 * x 17) + 0 * (0 * x 18 - 0 * x 20) + 0 * (0 * x 21 - 0 * x 23)) + (0 * (1 * x 0 - 0 * x 2) + (-1) * (1 * x 3 - 0 * x 5) + 0 * (1 * x 6 - 0 * x 8) + 0 * (1 * x 9 - 0 * x 11) + 0 * (1 * x 12 - 0 * x 14) + 0 * (1 * x 15 - 0 * x 17) + 0 * (1 * x 18 - 0 * x 20) + 0 * (1 * x 21 - 0 * x 23)))) + (-(s * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + (-1) * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23))) + h * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + (-1) * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

theorem dRow11074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 11 := by
  refine row_of_split074 h s x 11 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s) / (h)) * x 6 + (s) * x 16 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 22
    = s⁻¹ * (0 * x 23 + 0 * 0 + 0 * 0 + 0 * (-x 14) + 0 * x 11 + (-1) * 0 + 0 * 0 + 0 * (-x 2)) + h⁻¹ * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + (-1) * (1 * x 22 - 0 * x 21) + s * ((0 * (0 * x 1 - 1 * x 0) + 0 * (0 * x 4 - 1 * x 3) + 1 * (0 * x 7 - 1 * x 6) + 0 * (0 * x 10 - 1 * x 9) + 0 * (0 * x 13 - 1 * x 12) + 0 * (0 * x 16 - 1 * x 15) + 0 * (0 * x 19 - 1 * x 18) + 0 * (0 * x 22 - 1 * x 21)) + (0 * (0 * x 1 - 0 * x 0) + (-1) * (0 * x 4 - 0 * x 3) + 0 * (0 * x 7 - 0 * x 6) + 0 * (0 * x 10 - 0 * x 9) + 0 * (0 * x 13 - 0 * x 12) + 0 * (0 * x 16 - 0 * x 15) + 0 * (0 * x 19 - 0 * x 18) + 0 * (0 * x 22 - 0 * x 21)))) + (-(s * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + (-1) * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21))) + h * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + (-1) * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRow12074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 12 := by
  refine row_of_split074 h s x 12 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s) / (h)) * x 5 + (s / (h)) * x 7
    = s⁻¹ * (0 * x 21 + 0 * 0 + 0 * 0 + 0 * (-x 12) + 0 * x 9 + 0 * 0 + 1 * 0 + 0 * (-x 0)) + h⁻¹ * ((-1) * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22) + s * ((0 * (1 * x 2 - 0 * x 1) + (-1) * (1 * x 5 - 0 * x 4) + 0 * (1 * x 8 - 0 * x 7) + 0 * (1 * x 11 - 0 * x 10) + 0 * (1 * x 14 - 0 * x 13) + 0 * (1 * x 17 - 0 * x 16) + 0 * (1 * x 20 - 0 * x 19) + 0 * (1 * x 23 - 0 * x 22)) + (0 * (0 * x 2 - 1 * x 1) + 0 * (0 * x 5 - 1 * x 4) + (-1) * (0 * x 8 - 1 * x 7) + 0 * (0 * x 11 - 1 * x 10) + 0 * (0 * x 14 - 1 * x 13) + 0 * (0 * x 17 - 1 * x 16) + 0 * (0 * x 20 - 1 * x 19) + 0 * (0 * x 23 - 1 * x 22)))) + (-(s * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 1 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22))) + h * ((-1) * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRow13074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 13 := by
  refine row_of_split074 h s x 13 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (((1 : ℝ) + h ^ 2) / (h)) * x 2 + (-(s) / (h)) * x 6 + (s) * x 20
    = s⁻¹ * (0 * x 22 + 0 * 0 + 0 * 0 + 0 * (-x 13) + 0 * x 10 + 0 * 0 + 1 * 0 + 0 * (-x 1)) + h⁻¹ * ((-1) * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23) + s * ((0 * (0 * x 0 - 0 * x 2) + (-1) * (0 * x 3 - 0 * x 5) + 0 * (0 * x 6 - 0 * x 8) + 0 * (0 * x 9 - 0 * x 11) + 0 * (0 * x 12 - 0 * x 14) + 0 * (0 * x 15 - 0 * x 17) + 0 * (0 * x 18 - 0 * x 20) + 0 * (0 * x 21 - 0 * x 23)) + (0 * (1 * x 0 - 0 * x 2) + 0 * (1 * x 3 - 0 * x 5) + (-1) * (1 * x 6 - 0 * x 8) + 0 * (1 * x 9 - 0 * x 11) + 0 * (1 * x 12 - 0 * x 14) + 0 * (1 * x 15 - 0 * x 17) + 0 * (1 * x 18 - 0 * x 20) + 0 * (1 * x 21 - 0 * x 23)))) + (-(s * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 1 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23))) + h * ((-1) * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

theorem dRow14074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 14 := by
  refine row_of_split074 h s x 14 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 1 + (s / (h)) * x 3 + (-(s)) * x 19
    = s⁻¹ * (0 * x 23 + 0 * 0 + 0 * 0 + 0 * (-x 14) + 0 * x 11 + 0 * 0 + 1 * 0 + 0 * (-x 2)) + h⁻¹ * ((-1) * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21) + s * ((0 * (0 * x 1 - 1 * x 0) + (-1) * (0 * x 4 - 1 * x 3) + 0 * (0 * x 7 - 1 * x 6) + 0 * (0 * x 10 - 1 * x 9) + 0 * (0 * x 13 - 1 * x 12) + 0 * (0 * x 16 - 1 * x 15) + 0 * (0 * x 19 - 1 * x 18) + 0 * (0 * x 22 - 1 * x 21)) + (0 * (0 * x 1 - 0 * x 0) + 0 * (0 * x 4 - 0 * x 3) + (-1) * (0 * x 7 - 0 * x 6) + 0 * (0 * x 10 - 0 * x 9) + 0 * (0 * x 13 - 0 * x 12) + 0 * (0 * x 16 - 0 * x 15) + 0 * (0 * x 19 - 0 * x 18) + 0 * (0 * x 22 - 0 * x 21)))) + (-(s * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 1 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21))) + h * ((-1) * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRow15074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 15 := by
  refine row_of_split074 h s x 15 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s) / (h)) * x 2 + ((-1 : ℝ) / (s)) * x 12 + (s / (h)) * x 22
    = s⁻¹ * (0 * x 21 + 0 * 0 + 0 * 0 + 1 * (-x 12) + 0 * x 9 + 0 * 0 + 0 * 0 + 0 * (-x 0)) + h⁻¹ * (0 * (0 * x 2 - 0 * x 1) + 1 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22) + s * (((-1) * (1 * x 2 - 0 * x 1) + 0 * (1 * x 5 - 0 * x 4) + 0 * (1 * x 8 - 0 * x 7) + 0 * (1 * x 11 - 0 * x 10) + 0 * (1 * x 14 - 0 * x 13) + 0 * (1 * x 17 - 0 * x 16) + 0 * (1 * x 20 - 0 * x 19) + 0 * (1 * x 23 - 0 * x 22)) + (0 * (0 * x 2 - 1 * x 1) + 0 * (0 * x 5 - 1 * x 4) + 0 * (0 * x 8 - 1 * x 7) + 0 * (0 * x 11 - 1 * x 10) + 0 * (0 * x 14 - 1 * x 13) + 0 * (0 * x 17 - 1 * x 16) + 0 * (0 * x 20 - 1 * x 19) + (-1) * (0 * x 23 - 1 * x 22)))) + (-(s * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 1 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22))) + h * (0 * (0 * x 2 - 0 * x 1) + 1 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRowsMiddle074 (h s : ℝ) (hh : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2)
    (x : Fin 24 → ℝ) :
    ∀ j : Fin 24, 8 ≤ j.val → j.val < 16 → DRow074 h s x j := by
  intro j hj
  intro hj2
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact dRow08074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow09074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow10074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow11074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow12074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow13074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow14074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow15074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact absurd hj2 (by decide)
  · exact absurd hj2 (by decide)
  · exact absurd hj2 (by decide)
  · exact absurd hj2 (by decide)
  · exact absurd hj2 (by decide)
  · exact absurd hj2 (by decide)
  · exact absurd hj2 (by decide)
  · exact absurd hj2 (by decide)

end KWLaneB074
