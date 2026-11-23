/-
Packet 074 lane C -- the eight `D` rows 16..23 of the exact `DMap073` clause.

Every row is proved against the frozen `KWRows074.RHS074` restatement through the
generic `rowLift074` / `rowLie074` expansions: no `formIdx` unfolding, no sampled
height, no assumed coefficient premise.  Row 4 is REUSED from the frozen interface.
-/
import RowsInterface074

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWLaneC074

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWRows074
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

theorem dRow16074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 16 := by
  refine row_of_split074 h s x 16 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 5 + (s) * x 11 + ((-1 : ℝ) / (s)) * x 13 + (-(s) / (h)) * x 21
    = s⁻¹ * (0 * x 22 + 0 * 0 + 0 * 0 + 1 * (-x 13) + 0 * x 10 + 0 * 0 + 0 * 0 + 0 * (-x 1)) + h⁻¹ * (0 * (0 * x 0 - 1 * x 2) + 1 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23) + s * (((-1) * (0 * x 0 - 0 * x 2) + 0 * (0 * x 3 - 0 * x 5) + 0 * (0 * x 6 - 0 * x 8) + 0 * (0 * x 9 - 0 * x 11) + 0 * (0 * x 12 - 0 * x 14) + 0 * (0 * x 15 - 0 * x 17) + 0 * (0 * x 18 - 0 * x 20) + 0 * (0 * x 21 - 0 * x 23)) + (0 * (1 * x 0 - 0 * x 2) + 0 * (1 * x 3 - 0 * x 5) + 0 * (1 * x 6 - 0 * x 8) + 0 * (1 * x 9 - 0 * x 11) + 0 * (1 * x 12 - 0 * x 14) + 0 * (1 * x 15 - 0 * x 17) + 0 * (1 * x 18 - 0 * x 20) + (-1) * (1 * x 21 - 0 * x 23)))) + (-(s * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 1 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23))) + h * (0 * (0 * x 0 - 1 * x 2) + 1 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

theorem dRow17074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 17 := by
  refine row_of_split074 h s x 17 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (s / (h)) * x 0 + (((1 : ℝ) + h ^ 2) / (h)) * x 4 + (-(s)) * x 10 + ((-1 : ℝ) / (s)) * x 14
    = s⁻¹ * (0 * x 23 + 0 * 0 + 0 * 0 + 1 * (-x 14) + 0 * x 11 + 0 * 0 + 0 * 0 + 0 * (-x 2)) + h⁻¹ * (0 * (1 * x 1 - 0 * x 0) + 1 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21) + s * (((-1) * (0 * x 1 - 1 * x 0) + 0 * (0 * x 4 - 1 * x 3) + 0 * (0 * x 7 - 1 * x 6) + 0 * (0 * x 10 - 1 * x 9) + 0 * (0 * x 13 - 1 * x 12) + 0 * (0 * x 16 - 1 * x 15) + 0 * (0 * x 19 - 1 * x 18) + 0 * (0 * x 22 - 1 * x 21)) + (0 * (0 * x 1 - 0 * x 0) + 0 * (0 * x 4 - 0 * x 3) + 0 * (0 * x 7 - 0 * x 6) + 0 * (0 * x 10 - 0 * x 9) + 0 * (0 * x 13 - 0 * x 12) + 0 * (0 * x 16 - 0 * x 15) + 0 * (0 * x 19 - 0 * x 18) + (-1) * (0 * x 22 - 0 * x 21)))) + (-(s * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 1 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21))) + h * (0 * (1 * x 1 - 0 * x 0) + 1 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRow18074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 18 := by
  refine row_of_split074 h s x 18 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (s / (h)) * x 1 + ((-1 : ℝ) / (s)) * x 9 + (s / (h)) * x 23
    = s⁻¹ * (0 * x 21 + 0 * 0 + 0 * 0 + 0 * (-x 12) + (-1) * x 9 + 0 * 0 + 0 * 0 + 0 * (-x 0)) + h⁻¹ * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 1 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22) + s * ((0 * (1 * x 2 - 0 * x 1) + 0 * (1 * x 5 - 0 * x 4) + 0 * (1 * x 8 - 0 * x 7) + 0 * (1 * x 11 - 0 * x 10) + 0 * (1 * x 14 - 0 * x 13) + 0 * (1 * x 17 - 0 * x 16) + 0 * (1 * x 20 - 0 * x 19) + 1 * (1 * x 23 - 0 * x 22)) + ((-1) * (0 * x 2 - 1 * x 1) + 0 * (0 * x 5 - 1 * x 4) + 0 * (0 * x 8 - 1 * x 7) + 0 * (0 * x 11 - 1 * x 10) + 0 * (0 * x 14 - 1 * x 13) + 0 * (0 * x 17 - 1 * x 16) + 0 * (0 * x 20 - 1 * x 19) + 0 * (0 * x 23 - 1 * x 22)))) + (-(s * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + (-1) * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22))) + h * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 1 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRow19074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 19 := by
  refine row_of_split074 h s x 19 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s) / (h)) * x 0 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 8 + ((-1 : ℝ) / (s)) * x 10 + (-(s)) * x 14
    = s⁻¹ * (0 * x 22 + 0 * 0 + 0 * 0 + 0 * (-x 13) + (-1) * x 10 + 0 * 0 + 0 * 0 + 0 * (-x 1)) + h⁻¹ * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 1 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23) + s * ((0 * (0 * x 0 - 0 * x 2) + 0 * (0 * x 3 - 0 * x 5) + 0 * (0 * x 6 - 0 * x 8) + 0 * (0 * x 9 - 0 * x 11) + 0 * (0 * x 12 - 0 * x 14) + 0 * (0 * x 15 - 0 * x 17) + 0 * (0 * x 18 - 0 * x 20) + 1 * (0 * x 21 - 0 * x 23)) + ((-1) * (1 * x 0 - 0 * x 2) + 0 * (1 * x 3 - 0 * x 5) + 0 * (1 * x 6 - 0 * x 8) + 0 * (1 * x 9 - 0 * x 11) + 0 * (1 * x 12 - 0 * x 14) + 0 * (1 * x 15 - 0 * x 17) + 0 * (1 * x 18 - 0 * x 20) + 0 * (1 * x 21 - 0 * x 23)))) + (-(s * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + (-1) * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23))) + h * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 1 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

theorem dRow20074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 20 := by
  refine row_of_split074 h s x 20 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (((1 : ℝ) + h ^ 2) / (h)) * x 7 + ((-1 : ℝ) / (s)) * x 11 + (s) * x 13 + (-(s) / (h)) * x 21
    = s⁻¹ * (0 * x 23 + 0 * 0 + 0 * 0 + 0 * (-x 14) + (-1) * x 11 + 0 * 0 + 0 * 0 + 0 * (-x 2)) + h⁻¹ * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 1 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21) + s * ((0 * (0 * x 1 - 1 * x 0) + 0 * (0 * x 4 - 1 * x 3) + 0 * (0 * x 7 - 1 * x 6) + 0 * (0 * x 10 - 1 * x 9) + 0 * (0 * x 13 - 1 * x 12) + 0 * (0 * x 16 - 1 * x 15) + 0 * (0 * x 19 - 1 * x 18) + 1 * (0 * x 22 - 1 * x 21)) + ((-1) * (0 * x 1 - 0 * x 0) + 0 * (0 * x 4 - 0 * x 3) + 0 * (0 * x 7 - 0 * x 6) + 0 * (0 * x 10 - 0 * x 9) + 0 * (0 * x 13 - 0 * x 12) + 0 * (0 * x 16 - 0 * x 15) + 0 * (0 * x 19 - 0 * x 18) + 0 * (0 * x 22 - 0 * x 21)))) + (-(s * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + (-1) * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21))) + h * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 1 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRow21074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 21 := by
  refine row_of_split074 h s x 21 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s) / (h)) * x 16 + (-(s) / (h)) * x 20
    = s⁻¹ * (0 * x 21 + (-1) * 0 + 0 * 0 + 0 * (-x 12) + 0 * x 9 + 0 * 0 + 0 * 0 + 0 * (-x 0)) + h⁻¹ * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 1 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22) + s * ((0 * (1 * x 2 - 0 * x 1) + 0 * (1 * x 5 - 0 * x 4) + 0 * (1 * x 8 - 0 * x 7) + 0 * (1 * x 11 - 0 * x 10) + 0 * (1 * x 14 - 0 * x 13) + 0 * (1 * x 17 - 0 * x 16) + (-1) * (1 * x 20 - 0 * x 19) + 0 * (1 * x 23 - 0 * x 22)) + (0 * (0 * x 2 - 1 * x 1) + 0 * (0 * x 5 - 1 * x 4) + 0 * (0 * x 8 - 1 * x 7) + 0 * (0 * x 11 - 1 * x 10) + 0 * (0 * x 14 - 1 * x 13) + 1 * (0 * x 17 - 1 * x 16) + 0 * (0 * x 20 - 1 * x 19) + 0 * (0 * x 23 - 1 * x 22)))) + (-(s * (0 * (0 * x 2 - 0 * x 1) + (-1) * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22))) + h * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 1 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRow22074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 22 := by
  refine row_of_split074 h s x 22 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s)) * x 5 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 11 + (s / (h)) * x 15
    = s⁻¹ * (0 * x 22 + (-1) * 0 + 0 * 0 + 0 * (-x 13) + 0 * x 10 + 0 * 0 + 0 * 0 + 0 * (-x 1)) + h⁻¹ * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 1 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23) + s * ((0 * (0 * x 0 - 0 * x 2) + 0 * (0 * x 3 - 0 * x 5) + 0 * (0 * x 6 - 0 * x 8) + 0 * (0 * x 9 - 0 * x 11) + 0 * (0 * x 12 - 0 * x 14) + 0 * (0 * x 15 - 0 * x 17) + (-1) * (0 * x 18 - 0 * x 20) + 0 * (0 * x 21 - 0 * x 23)) + (0 * (1 * x 0 - 0 * x 2) + 0 * (1 * x 3 - 0 * x 5) + 0 * (1 * x 6 - 0 * x 8) + 0 * (1 * x 9 - 0 * x 11) + 0 * (1 * x 12 - 0 * x 14) + 1 * (1 * x 15 - 0 * x 17) + 0 * (1 * x 18 - 0 * x 20) + 0 * (1 * x 21 - 0 * x 23)))) + (-(s * (0 * (0 * x 0 - 1 * x 2) + (-1) * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23))) + h * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 1 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

theorem dRow23074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 23 := by
  refine row_of_split074 h s x 23 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (s) * x 4 + (((1 : ℝ) + h ^ 2) / (h)) * x 10 + (s / (h)) * x 18
    = s⁻¹ * (0 * x 23 + (-1) * 0 + 0 * 0 + 0 * (-x 14) + 0 * x 11 + 0 * 0 + 0 * 0 + 0 * (-x 2)) + h⁻¹ * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 1 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21) + s * ((0 * (0 * x 1 - 1 * x 0) + 0 * (0 * x 4 - 1 * x 3) + 0 * (0 * x 7 - 1 * x 6) + 0 * (0 * x 10 - 1 * x 9) + 0 * (0 * x 13 - 1 * x 12) + 0 * (0 * x 16 - 1 * x 15) + (-1) * (0 * x 19 - 1 * x 18) + 0 * (0 * x 22 - 1 * x 21)) + (0 * (0 * x 1 - 0 * x 0) + 0 * (0 * x 4 - 0 * x 3) + 0 * (0 * x 7 - 0 * x 6) + 0 * (0 * x 10 - 0 * x 9) + 0 * (0 * x 13 - 0 * x 12) + 1 * (0 * x 16 - 0 * x 15) + 0 * (0 * x 19 - 0 * x 18) + 0 * (0 * x 22 - 0 * x 21)))) + (-(s * (0 * (1 * x 1 - 0 * x 0) + (-1) * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21))) + h * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 1 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRowsLast074 (h s : ℝ) (hh : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2)
    (x : Fin 24 → ℝ) :
    ∀ j : Fin 24, 16 ≤ j.val → DRow074 h s x j := by
  intro j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact dRow16074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow17074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow18074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow19074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow20074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow21074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow22074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow23074 h s (ne_of_gt hh) (ne_of_gt hs) x

end KWLaneC074
