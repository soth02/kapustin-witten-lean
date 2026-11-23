/-
Packet 102 -- **frozen shared scalar data** for the actual R coefficient block.

Parent-owned, written before any lane dispatch and not changed afterwards.

* `RFamily102 h s x` is the twelve-alternative normalized family fixed VERBATIM
  by the frozen 102 plan.  It never acquires an arbitrary-entry clause.
* `shapeR102` enumerates the 26 distinct RAW expressions of the accepted
  `KWSparse097.Rtab097N` (132 explicit clauses) plus the default `0`,
  transcribed character-for-character from
  `work/auto-kw-angular-review-097/src/SparseRSTables097.lean`.
* `idx102 a b` is the parallel index table with EXACTLY the same clause order,
  so `Rtab097N a b h s = shapeR102 (idx102 a b) h s` is one matcher split away.

No new mathematical claim is made here; these are definitions only.
-/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWRFamily102

open KWPhysK2096 KWSparse097

/-- **Frozen normalized scalar family** (verbatim from the 102 plan). -/
def RFamily102 (h s x : ℝ) : Prop :=
  x = 0
  ∨ x = 1 / s ^ 2 + 2 * s ^ 2 / h ^ 2
  ∨ x = 2 + 1 / s ^ 2 + 2 / h ^ 2
  ∨ x = 2 * s ^ 2 / h ^ 2
  ∨ x = 2 + 2 / h ^ 2
  ∨ |x| = 4 * h ^ 2
  ∨ |x| = 4 * h * s
  ∨ |x| = 2 * s * (1 + 1 / h ^ 2)
  ∨ |x| = |4 * s ^ 2 - 2 / h ^ 2|
  ∨ |x| = 2
  ∨ |x| = 2 * h
  ∨ |x| = 2 * s ^ 2 / h ^ 2

/-- The 26 distinct raw table expressions, plus `0` at index `0`. -/
noncomputable def shapeR102 : ℕ → ℝ → ℝ → ℝ
  | 1, h, s => -h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / s ^ 2 + (2 : ℝ) * s ^ 2 / h ^ 2
  | 2, h, s => h ^ 2 / s + s - (1 : ℝ) / s
  | 3, h, s => -(2 : ℝ) * h - (2 : ℝ) * s ^ 2 / h + (2 : ℝ) / h
  | 4, h, s => (2 : ℝ) * h + (2 : ℝ) * s ^ 2 / h - (2 : ℝ) / h
  | 5, h, s => h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / s ^ 2 + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2
  | 6, h, s => -h ^ 2 / s - s + (1 : ℝ) / s
  | 7, h, s => h / s + s / h - (1 : ℝ) / (h * s)
  | 8, h, s => -(1 : ℝ) + s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2
  | 9, h, s => -h / s - s / h + (1 : ℝ) / (h * s)
  | 10, h, s => (1 : ℝ) - s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2
  | 11, h, s => -h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * s ^ 2 / h ^ 2
  | 12, h, s => -h ^ 3 / s ^ 3 - h / s + h / s ^ 3
  | 13, h, s => -(2 : ℝ) * h
  | 14, h, s => (2 : ℝ) * h
  | 15, h, s => h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2
  | 16, h, s => -(4 : ℝ) * h ^ 2 + (1 : ℝ) + s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2
  | 17, h, s => (2 : ℝ) * h ^ 3 / s - (2 : ℝ) * h * s - h / s + s / h - (1 : ℝ) / (h * s)
  | 18, h, s => (4 : ℝ) * h ^ 2 - (1 : ℝ) - s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2
  | 19, h, s => -(2 : ℝ) * h ^ 3 / s + (2 : ℝ) * h * s + h / s - s / h + (1 : ℝ) / (h * s)
  | 20, h, s => h ^ 3 / s ^ 3 + h / s - h / s ^ 3
  | 21, h, s => -h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2
  | 22, h, s => h ^ 2 / s - s - (1 : ℝ) / s - (2 : ℝ) * s / h ^ 2
  | 23, h, s => -(4 : ℝ) * h ^ 2 + (3 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2
  | 24, h, s => (4 : ℝ) * h ^ 2 - (3 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2
  | 25, h, s => -(1 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2
  | 26, h, s => (1 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2
  | _, _, _ => 0

/-- Parallel index table: same clause order as `KWSparse097.Rtab097N`. -/
def idx102 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, 4 => 2
  | 0, 8 => 2
  | 0, 10 => 3
  | 0, 14 => 4
  | 1, 1 => 5
  | 1, 3 => 6
  | 1, 9 => 4
  | 1, 17 => 7
  | 1, 23 => 8
  | 2, 2 => 5
  | 2, 6 => 6
  | 2, 12 => 3
  | 2, 16 => 9
  | 2, 22 => 10
  | 3, 1 => 6
  | 3, 3 => 11
  | 3, 9 => 12
  | 3, 17 => 13
  | 3, 19 => 14
  | 3, 23 => 6
  | 4, 0 => 2
  | 4, 4 => 15
  | 4, 8 => 16
  | 4, 10 => 12
  | 4, 14 => 17
  | 4, 18 => 13
  | 5, 5 => 15
  | 5, 7 => 18
  | 5, 11 => 12
  | 5, 13 => 19
  | 5, 15 => 14
  | 5, 21 => 2
  | 6, 2 => 6
  | 6, 6 => 11
  | 6, 12 => 20
  | 6, 16 => 14
  | 6, 20 => 14
  | 6, 22 => 2
  | 7, 5 => 18
  | 7, 7 => 15
  | 7, 11 => 17
  | 7, 13 => 20
  | 7, 15 => 13
  | 7, 21 => 6
  | 8, 0 => 2
  | 8, 4 => 16
  | 8, 8 => 15
  | 8, 10 => 19
  | 8, 14 => 20
  | 8, 18 => 13
  | 9, 1 => 4
  | 9, 9 => 1
  | 9, 17 => 21
  | 9, 19 => 22
  | 9, 23 => 4
  | 10, 0 => 3
  | 10, 8 => 19
  | 10, 10 => 5
  | 10, 14 => 23
  | 10, 18 => 21
  | 11, 7 => 17
  | 11, 11 => 5
  | 11, 13 => 24
  | 11, 15 => 22
  | 11, 21 => 3
  | 12, 2 => 3
  | 12, 12 => 1
  | 12, 16 => 21
  | 12, 20 => 21
  | 12, 22 => 4
  | 13, 5 => 19
  | 13, 11 => 24
  | 13, 13 => 5
  | 13, 15 => 22
  | 13, 21 => 3
  | 14, 0 => 4
  | 14, 4 => 17
  | 14, 10 => 23
  | 14, 14 => 5
  | 14, 18 => 22
  | 15, 5 => 14
  | 15, 7 => 13
  | 15, 11 => 22
  | 15, 13 => 22
  | 15, 15 => 11
  | 15, 21 => 12
  | 16, 2 => 9
  | 16, 6 => 14
  | 16, 12 => 21
  | 16, 16 => 15
  | 16, 20 => 25
  | 16, 22 => 12
  | 17, 1 => 7
  | 17, 3 => 13
  | 17, 9 => 21
  | 17, 17 => 15
  | 17, 19 => 26
  | 17, 23 => 12
  | 18, 0 => 20
  | 18, 4 => 13
  | 18, 8 => 13
  | 18, 10 => 21
  | 18, 14 => 22
  | 18, 18 => 11
  | 19, 1 => 20
  | 19, 3 => 14
  | 19, 9 => 22
  | 19, 17 => 26
  | 19, 19 => 15
  | 19, 23 => 9
  | 20, 2 => 20
  | 20, 6 => 14
  | 20, 12 => 21
  | 20, 16 => 25
  | 20, 20 => 15
  | 20, 22 => 7
  | 21, 5 => 2
  | 21, 7 => 6
  | 21, 11 => 3
  | 21, 13 => 3
  | 21, 21 => 1
  | 22, 2 => 10
  | 22, 6 => 2
  | 22, 12 => 4
  | 22, 20 => 7
  | 22, 22 => 5
  | 23, 1 => 8
  | 23, 3 => 6
  | 23, 9 => 4
  | 23, 19 => 9
  | 23, 23 => 5
  | _, _ => 0

end KWRFamily102
