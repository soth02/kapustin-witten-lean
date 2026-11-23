/-
Packet 074 lane A -- the eight `D` rows 0..7 of the exact `DMap073` clause.

Every row is proved against the frozen `KWRows074.RHS074` restatement through the
generic `rowLift074` / `rowLie074` expansions: no `formIdx` unfolding, no sampled
height, no assumed coefficient premise.  Row 4 is REUSED from the frozen interface.
-/
import RowsInterface074

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWLaneA074

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWRows074
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

theorem dRow00074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 0 := by
  refine row_of_split074 h s x 0 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (s / (h)) * x 17 + (-(s) / (h)) * x 19
    = s⁻¹ * (0 * x 21 + 0 * 0 + 1 * 0 + 0 * (-x 12) + 0 * x 9 + 0 * 0 + 0 * 0 + 0 * (-x 0)) + h⁻¹ * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 1 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22) + s * ((0 * (1 * x 2 - 0 * x 1) + 0 * (1 * x 5 - 0 * x 4) + 0 * (1 * x 8 - 0 * x 7) + 0 * (1 * x 11 - 0 * x 10) + 0 * (1 * x 14 - 0 * x 13) + 1 * (1 * x 17 - 0 * x 16) + 0 * (1 * x 20 - 0 * x 19) + 0 * (1 * x 23 - 0 * x 22)) + (0 * (0 * x 2 - 1 * x 1) + 0 * (0 * x 5 - 1 * x 4) + 0 * (0 * x 8 - 1 * x 7) + 0 * (0 * x 11 - 1 * x 10) + 0 * (0 * x 14 - 1 * x 13) + 0 * (0 * x 17 - 1 * x 16) + 1 * (0 * x 20 - 1 * x 19) + 0 * (0 * x 23 - 1 * x 22)))) + (-(s * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 1 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22))) + h * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 1 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRow01074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 1 := by
  refine row_of_split074 h s x 1 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (s) * x 8 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 14 + (s / (h)) * x 18
    = s⁻¹ * (0 * x 22 + 0 * 0 + 1 * 0 + 0 * (-x 13) + 0 * x 10 + 0 * 0 + 0 * 0 + 0 * (-x 1)) + h⁻¹ * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 1 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23) + s * ((0 * (0 * x 0 - 0 * x 2) + 0 * (0 * x 3 - 0 * x 5) + 0 * (0 * x 6 - 0 * x 8) + 0 * (0 * x 9 - 0 * x 11) + 0 * (0 * x 12 - 0 * x 14) + 1 * (0 * x 15 - 0 * x 17) + 0 * (0 * x 18 - 0 * x 20) + 0 * (0 * x 21 - 0 * x 23)) + (0 * (1 * x 0 - 0 * x 2) + 0 * (1 * x 3 - 0 * x 5) + 0 * (1 * x 6 - 0 * x 8) + 0 * (1 * x 9 - 0 * x 11) + 0 * (1 * x 12 - 0 * x 14) + 0 * (1 * x 15 - 0 * x 17) + 1 * (1 * x 18 - 0 * x 20) + 0 * (1 * x 21 - 0 * x 23)))) + (-(s * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 1 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23))) + h * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 1 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

theorem dRow02074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 2 := by
  refine row_of_split074 h s x 2 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s)) * x 7 + (((1 : ℝ) + h ^ 2) / (h)) * x 13 + (-(s) / (h)) * x 15
    = s⁻¹ * (0 * x 23 + 0 * 0 + 1 * 0 + 0 * (-x 14) + 0 * x 11 + 0 * 0 + 0 * 0 + 0 * (-x 2)) + h⁻¹ * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 1 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21) + s * ((0 * (0 * x 1 - 1 * x 0) + 0 * (0 * x 4 - 1 * x 3) + 0 * (0 * x 7 - 1 * x 6) + 0 * (0 * x 10 - 1 * x 9) + 0 * (0 * x 13 - 1 * x 12) + 1 * (0 * x 16 - 1 * x 15) + 0 * (0 * x 19 - 1 * x 18) + 0 * (0 * x 22 - 1 * x 21)) + (0 * (0 * x 1 - 0 * x 0) + 0 * (0 * x 4 - 0 * x 3) + 0 * (0 * x 7 - 0 * x 6) + 0 * (0 * x 10 - 0 * x 9) + 0 * (0 * x 13 - 0 * x 12) + 0 * (0 * x 16 - 0 * x 15) + 1 * (0 * x 19 - 0 * x 18) + 0 * (0 * x 22 - 0 * x 21)))) + (-(s * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 1 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21))) + h * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 1 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRow03074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 3 := by
  refine row_of_split074 h s x 3 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show ((-1 : ℝ) / (s)) * x 0 + (-(s) / (h)) * x 10 + (s / (h)) * x 14
    = s⁻¹ * (0 * x 21 + 0 * 0 + 0 * 0 + 0 * (-x 12) + 0 * x 9 + 0 * 0 + 0 * 0 + 1 * (-x 0)) + h⁻¹ * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + (-1) * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22) + s * ((0 * (1 * x 2 - 0 * x 1) + 0 * (1 * x 5 - 0 * x 4) + 0 * (1 * x 8 - 0 * x 7) + 0 * (1 * x 11 - 0 * x 10) + 1 * (1 * x 14 - 0 * x 13) + 0 * (1 * x 17 - 0 * x 16) + 0 * (1 * x 20 - 0 * x 19) + 0 * (1 * x 23 - 0 * x 22)) + (0 * (0 * x 2 - 1 * x 1) + 0 * (0 * x 5 - 1 * x 4) + 0 * (0 * x 8 - 1 * x 7) + 1 * (0 * x 11 - 1 * x 10) + 0 * (0 * x 14 - 1 * x 13) + 0 * (0 * x 17 - 1 * x 16) + 0 * (0 * x 20 - 1 * x 19) + 0 * (0 * x 23 - 1 * x 22)))) + (-(s * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 1 * (0 * x 23 - 0 * x 22))) + h * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + (-1) * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRow05074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 5 := by
  refine row_of_split074 h s x 5 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show ((-1 : ℝ) / (s)) * x 2 + (-(s) / (h)) * x 12 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 16 + (-(s)) * x 22
    = s⁻¹ * (0 * x 23 + 0 * 0 + 0 * 0 + 0 * (-x 14) + 0 * x 11 + 0 * 0 + 0 * 0 + 1 * (-x 2)) + h⁻¹ * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + (-1) * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21) + s * ((0 * (0 * x 1 - 1 * x 0) + 0 * (0 * x 4 - 1 * x 3) + 0 * (0 * x 7 - 1 * x 6) + 0 * (0 * x 10 - 1 * x 9) + 1 * (0 * x 13 - 1 * x 12) + 0 * (0 * x 16 - 1 * x 15) + 0 * (0 * x 19 - 1 * x 18) + 0 * (0 * x 22 - 1 * x 21)) + (0 * (0 * x 1 - 0 * x 0) + 0 * (0 * x 4 - 0 * x 3) + 0 * (0 * x 7 - 0 * x 6) + 1 * (0 * x 10 - 0 * x 9) + 0 * (0 * x 13 - 0 * x 12) + 0 * (0 * x 16 - 0 * x 15) + 0 * (0 * x 19 - 0 * x 18) + 0 * (0 * x 22 - 0 * x 21)))) + (-(s * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + 0 * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 1 * (1 * x 22 - 0 * x 21))) + h * (0 * (1 * x 1 - 0 * x 0) + 0 * (1 * x 4 - 0 * x 3) + 0 * (1 * x 7 - 0 * x 6) + 0 * (1 * x 10 - 0 * x 9) + 0 * (1 * x 13 - 0 * x 12) + (-1) * (1 * x 16 - 0 * x 15) + 0 * (1 * x 19 - 0 * x 18) + 0 * (1 * x 22 - 0 * x 21)))
  field_simp
  ring

theorem dRow06074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 6 := by
  refine row_of_split074 h s x 6 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s) / (h)) * x 11 + (-(s) / (h)) * x 13 + ((-1 : ℝ) / (s)) * x 21
    = s⁻¹ * ((-1) * x 21 + 0 * 0 + 0 * 0 + 0 * (-x 12) + 0 * x 9 + 0 * 0 + 0 * 0 + 0 * (-x 0)) + h⁻¹ * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + (-1) * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22) + s * ((0 * (1 * x 2 - 0 * x 1) + 0 * (1 * x 5 - 0 * x 4) + 0 * (1 * x 8 - 0 * x 7) + (-1) * (1 * x 11 - 0 * x 10) + 0 * (1 * x 14 - 0 * x 13) + 0 * (1 * x 17 - 0 * x 16) + 0 * (1 * x 20 - 0 * x 19) + 0 * (1 * x 23 - 0 * x 22)) + (0 * (0 * x 2 - 1 * x 1) + 0 * (0 * x 5 - 1 * x 4) + 0 * (0 * x 8 - 1 * x 7) + 0 * (0 * x 11 - 1 * x 10) + 1 * (0 * x 14 - 1 * x 13) + 0 * (0 * x 17 - 1 * x 16) + 0 * (0 * x 20 - 1 * x 19) + 0 * (0 * x 23 - 1 * x 22)))) + (-(s * ((-1) * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + 0 * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22))) + h * (0 * (0 * x 2 - 0 * x 1) + 0 * (0 * x 5 - 0 * x 4) + 0 * (0 * x 8 - 0 * x 7) + 0 * (0 * x 11 - 0 * x 10) + 0 * (0 * x 14 - 0 * x 13) + 0 * (0 * x 17 - 0 * x 16) + (-1) * (0 * x 20 - 0 * x 19) + 0 * (0 * x 23 - 0 * x 22)))
  field_simp
  ring

theorem dRow07074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 7 := by
  refine row_of_split074 h s x 7 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show (-(s)) * x 2 + (s / (h)) * x 12 + (((1 : ℝ) + h ^ 2) / (h)) * x 20 + ((-1 : ℝ) / (s)) * x 22
    = s⁻¹ * ((-1) * x 22 + 0 * 0 + 0 * 0 + 0 * (-x 13) + 0 * x 10 + 0 * 0 + 0 * 0 + 0 * (-x 1)) + h⁻¹ * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + (-1) * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23) + s * ((0 * (0 * x 0 - 0 * x 2) + 0 * (0 * x 3 - 0 * x 5) + 0 * (0 * x 6 - 0 * x 8) + (-1) * (0 * x 9 - 0 * x 11) + 0 * (0 * x 12 - 0 * x 14) + 0 * (0 * x 15 - 0 * x 17) + 0 * (0 * x 18 - 0 * x 20) + 0 * (0 * x 21 - 0 * x 23)) + (0 * (1 * x 0 - 0 * x 2) + 0 * (1 * x 3 - 0 * x 5) + 0 * (1 * x 6 - 0 * x 8) + 0 * (1 * x 9 - 0 * x 11) + 1 * (1 * x 12 - 0 * x 14) + 0 * (1 * x 15 - 0 * x 17) + 0 * (1 * x 18 - 0 * x 20) + 0 * (1 * x 21 - 0 * x 23)))) + (-(s * ((-1) * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23))) + h * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + (-1) * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

theorem dRowsFirst074 (h s : ℝ) (hh : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2)
    (x : Fin 24 → ℝ) :
    ∀ j : Fin 24, j.val < 8 → DRow074 h s x j := by
  intro j hj
  fin_cases j
  · exact dRow00074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow01074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow02074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow03074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact KWRows074.dRow04074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow05074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow06074 h s (ne_of_gt hh) (ne_of_gt hs) x
  · exact dRow07074 h s (ne_of_gt hh) (ne_of_gt hs) x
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

end KWLaneA074
