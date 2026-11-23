import B1Minors094
import B3Minors094
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace KWHardK2094

open Finset

/-- Raw unnormalised Laurent entries of `channel051.kmat(2, block)` on the four
frozen ordered six-slot blocks, in the accepted serialisation
`(sum rational * h^a * s^b) / (h^hp * s^sp)`.  Block order B1,B2,B3,B4. -/
noncomputable def K2E094 : ℕ → ℝ → ℝ → ℕ → ℕ → ℝ
  | 0, h, s, 0, 0 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 0, h, s, 0, 1 => (0:ℝ) / (s^2)
  | 0, h, s, 0, 2 => ((-4:ℝ)*h)
  | 0, h, s, 0, 3 => (0:ℝ)
  | 0, h, s, 0, 4 => (0:ℝ)
  | 0, h, s, 0, 5 => (0:ℝ)
  | 0, h, s, 1, 0 => (0:ℝ) / (s^2)
  | 0, h, s, 1, 1 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 0, h, s, 1, 2 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 0, h, s, 1, 3 => (0:ℝ)
  | 0, h, s, 1, 4 => ((-4:ℝ)) / (s^2)
  | 0, h, s, 1, 5 => (0:ℝ)
  | 0, h, s, 2, 0 => ((-4:ℝ)*h)
  | 0, h, s, 2, 1 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 0, h, s, 2, 2 => ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 0, h, s, 2, 3 => (0:ℝ)
  | 0, h, s, 2, 4 => (0:ℝ)
  | 0, h, s, 2, 5 => ((-8:ℝ))
  | 0, h, s, 3, 0 => (0:ℝ)
  | 0, h, s, 3, 1 => (0:ℝ)
  | 0, h, s, 3, 2 => (0:ℝ)
  | 0, h, s, 3, 3 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 0, h, s, 3, 4 => (0:ℝ) / (s^2)
  | 0, h, s, 3, 5 => ((4:ℝ)*h)
  | 0, h, s, 4, 0 => (0:ℝ)
  | 0, h, s, 4, 1 => ((-4:ℝ)) / (s^2)
  | 0, h, s, 4, 2 => (0:ℝ)
  | 0, h, s, 4, 3 => (0:ℝ) / (s^2)
  | 0, h, s, 4, 4 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 0, h, s, 4, 5 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 0, h, s, 5, 0 => (0:ℝ)
  | 0, h, s, 5, 1 => (0:ℝ)
  | 0, h, s, 5, 2 => ((-8:ℝ))
  | 0, h, s, 5, 3 => ((4:ℝ)*h)
  | 0, h, s, 5, 4 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 0, h, s, 5, 5 => ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 1, h, s, 0, 0 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 1, h, s, 0, 1 => (0:ℝ) / (s^2)
  | 1, h, s, 0, 2 => ((4:ℝ)*h)
  | 1, h, s, 0, 3 => (0:ℝ)
  | 1, h, s, 0, 4 => (0:ℝ)
  | 1, h, s, 0, 5 => (0:ℝ)
  | 1, h, s, 1, 0 => (0:ℝ) / (s^2)
  | 1, h, s, 1, 1 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 1, h, s, 1, 2 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 1, h, s, 1, 3 => (0:ℝ)
  | 1, h, s, 1, 4 => ((4:ℝ)) / (s^2)
  | 1, h, s, 1, 5 => (0:ℝ)
  | 1, h, s, 2, 0 => ((4:ℝ)*h)
  | 1, h, s, 2, 1 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 1, h, s, 2, 2 => ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 1, h, s, 2, 3 => (0:ℝ)
  | 1, h, s, 2, 4 => (0:ℝ)
  | 1, h, s, 2, 5 => ((8:ℝ))
  | 1, h, s, 3, 0 => (0:ℝ)
  | 1, h, s, 3, 1 => (0:ℝ)
  | 1, h, s, 3, 2 => (0:ℝ)
  | 1, h, s, 3, 3 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 1, h, s, 3, 4 => (0:ℝ) / (s^2)
  | 1, h, s, 3, 5 => ((-4:ℝ)*h)
  | 1, h, s, 4, 0 => (0:ℝ)
  | 1, h, s, 4, 1 => ((4:ℝ)) / (s^2)
  | 1, h, s, 4, 2 => (0:ℝ)
  | 1, h, s, 4, 3 => (0:ℝ) / (s^2)
  | 1, h, s, 4, 4 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 1, h, s, 4, 5 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 1, h, s, 5, 0 => (0:ℝ)
  | 1, h, s, 5, 1 => (0:ℝ)
  | 1, h, s, 5, 2 => ((8:ℝ))
  | 1, h, s, 5, 3 => ((-4:ℝ)*h)
  | 1, h, s, 5, 4 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 1, h, s, 5, 5 => ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 2, h, s, 0, 0 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 2, h, s, 0, 1 => ((-4:ℝ)*h)
  | 2, h, s, 0, 2 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 2, h, s, 0, 3 => (0:ℝ)
  | 2, h, s, 0, 4 => (0:ℝ)
  | 2, h, s, 0, 5 => (0:ℝ)
  | 2, h, s, 1, 0 => ((-4:ℝ)*h)
  | 2, h, s, 1, 1 => ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | 2, h, s, 1, 2 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 2, h, s, 1, 3 => (0:ℝ)
  | 2, h, s, 1, 4 => ((8:ℝ))
  | 2, h, s, 1, 5 => (0:ℝ)
  | 2, h, s, 2, 0 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 2, h, s, 2, 1 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 2, h, s, 2, 2 => ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2)
  | 2, h, s, 2, 3 => (0:ℝ)
  | 2, h, s, 2, 4 => (0:ℝ)
  | 2, h, s, 2, 5 => ((-8:ℝ)*h^2) / (s^2)
  | 2, h, s, 3, 0 => (0:ℝ)
  | 2, h, s, 3, 1 => (0:ℝ)
  | 2, h, s, 3, 2 => (0:ℝ)
  | 2, h, s, 3, 3 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 2, h, s, 3, 4 => ((4:ℝ)*h)
  | 2, h, s, 3, 5 => ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2)
  | 2, h, s, 4, 0 => (0:ℝ)
  | 2, h, s, 4, 1 => ((8:ℝ))
  | 2, h, s, 4, 2 => (0:ℝ)
  | 2, h, s, 4, 3 => ((4:ℝ)*h)
  | 2, h, s, 4, 4 => ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | 2, h, s, 4, 5 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 2, h, s, 5, 0 => (0:ℝ)
  | 2, h, s, 5, 1 => (0:ℝ)
  | 2, h, s, 5, 2 => ((-8:ℝ)*h^2) / (s^2)
  | 2, h, s, 5, 3 => ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2)
  | 2, h, s, 5, 4 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 2, h, s, 5, 5 => ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2)
  | 3, h, s, 0, 0 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 3, h, s, 0, 1 => ((4:ℝ)*h)
  | 3, h, s, 0, 2 => ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2)
  | 3, h, s, 0, 3 => (0:ℝ)
  | 3, h, s, 0, 4 => (0:ℝ)
  | 3, h, s, 0, 5 => (0:ℝ)
  | 3, h, s, 1, 0 => ((4:ℝ)*h)
  | 3, h, s, 1, 1 => ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | 3, h, s, 1, 2 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 3, h, s, 1, 3 => (0:ℝ)
  | 3, h, s, 1, 4 => ((-8:ℝ))
  | 3, h, s, 1, 5 => (0:ℝ)
  | 3, h, s, 2, 0 => ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2)
  | 3, h, s, 2, 1 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 3, h, s, 2, 2 => ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2)
  | 3, h, s, 2, 3 => (0:ℝ)
  | 3, h, s, 2, 4 => (0:ℝ)
  | 3, h, s, 2, 5 => ((8:ℝ)*h^2) / (s^2)
  | 3, h, s, 3, 0 => (0:ℝ)
  | 3, h, s, 3, 1 => (0:ℝ)
  | 3, h, s, 3, 2 => (0:ℝ)
  | 3, h, s, 3, 3 => ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2)
  | 3, h, s, 3, 4 => ((-4:ℝ)*h)
  | 3, h, s, 3, 5 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 3, h, s, 4, 0 => (0:ℝ)
  | 3, h, s, 4, 1 => ((-8:ℝ))
  | 3, h, s, 4, 2 => (0:ℝ)
  | 3, h, s, 4, 3 => ((-4:ℝ)*h)
  | 3, h, s, 4, 4 => ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | 3, h, s, 4, 5 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 3, h, s, 5, 0 => (0:ℝ)
  | 3, h, s, 5, 1 => (0:ℝ)
  | 3, h, s, 5, 2 => ((8:ℝ)*h^2) / (s^2)
  | 3, h, s, 5, 3 => ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2)
  | 3, h, s, 5, 4 => ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2)
  | 3, h, s, 5, 5 => ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2)
  | _, _, _, _, _ => 0

/-- The four hard K2 blocks as literal 6x6 real matrices at `s = sqrt (1 - h^2)`. -/
noncomputable def K2block094 (b : Fin 4) (h : ℝ) (i j : Fin 6) : ℝ :=
  K2E094 b.val h (Real.sqrt (1 - h ^ 2)) i.val j.val

/-- Ordered slot list of each block, exactly as frozen in `channel051.BLOCKS6`. -/
noncomputable def slots094 (b : Fin 4) : List ℕ :=
  match b.val with
  | 0 => [2, 3, 12, 28, 29, 38]
  | 1 => [4, 5, 14, 26, 27, 36]
  | 2 => [6, 16, 18, 31, 44, 46]
  | _ => [7, 20, 22, 30, 40, 42]

theorem Ke094_0_0_0 (h s : ℝ) : K2E094 0 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_0_0_0 (h : ℝ) : K2block094 0 h 0 0 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem Ke094_0_0_1 (h s : ℝ) : K2E094 0 h s 0 1 = (0:ℝ) / (s^2) := rfl
theorem Kb094_0_0_1 (h : ℝ) : K2block094 0 h 0 1 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem Ke094_0_0_2 (h s : ℝ) : K2E094 0 h s 0 2 = ((-4:ℝ)*h) := rfl
theorem Kb094_0_0_2 (h : ℝ) : K2block094 0 h 0 2 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 2 := rfl
theorem Ke094_0_0_3 (h s : ℝ) : K2E094 0 h s 0 3 = (0:ℝ) := rfl
theorem Kb094_0_0_3 (h : ℝ) : K2block094 0 h 0 3 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 3 := rfl
theorem Ke094_0_0_4 (h s : ℝ) : K2E094 0 h s 0 4 = (0:ℝ) := rfl
theorem Kb094_0_0_4 (h : ℝ) : K2block094 0 h 0 4 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 4 := rfl
theorem Ke094_0_0_5 (h s : ℝ) : K2E094 0 h s 0 5 = (0:ℝ) := rfl
theorem Kb094_0_0_5 (h : ℝ) : K2block094 0 h 0 5 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 5 := rfl
theorem Ke094_0_1_0 (h s : ℝ) : K2E094 0 h s 1 0 = (0:ℝ) / (s^2) := rfl
theorem Kb094_0_1_0 (h : ℝ) : K2block094 0 h 1 0 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem Ke094_0_1_1 (h s : ℝ) : K2E094 0 h s 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_0_1_1 (h : ℝ) : K2block094 0 h 1 1 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem Ke094_0_1_2 (h s : ℝ) : K2E094 0 h s 1 2 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_0_1_2 (h : ℝ) : K2block094 0 h 1 2 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 2 := rfl
theorem Ke094_0_1_3 (h s : ℝ) : K2E094 0 h s 1 3 = (0:ℝ) := rfl
theorem Kb094_0_1_3 (h : ℝ) : K2block094 0 h 1 3 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 3 := rfl
theorem Ke094_0_1_4 (h s : ℝ) : K2E094 0 h s 1 4 = ((-4:ℝ)) / (s^2) := rfl
theorem Kb094_0_1_4 (h : ℝ) : K2block094 0 h 1 4 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 4 := rfl
theorem Ke094_0_1_5 (h s : ℝ) : K2E094 0 h s 1 5 = (0:ℝ) := rfl
theorem Kb094_0_1_5 (h : ℝ) : K2block094 0 h 1 5 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 5 := rfl
theorem Ke094_0_2_0 (h s : ℝ) : K2E094 0 h s 2 0 = ((-4:ℝ)*h) := rfl
theorem Kb094_0_2_0 (h : ℝ) : K2block094 0 h 2 0 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 0 := rfl
theorem Ke094_0_2_1 (h s : ℝ) : K2E094 0 h s 2 1 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_0_2_1 (h : ℝ) : K2block094 0 h 2 1 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 1 := rfl
theorem Ke094_0_2_2 (h s : ℝ) : K2E094 0 h s 2 2 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem Kb094_0_2_2 (h : ℝ) : K2block094 0 h 2 2 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 2 := rfl
theorem Ke094_0_2_3 (h s : ℝ) : K2E094 0 h s 2 3 = (0:ℝ) := rfl
theorem Kb094_0_2_3 (h : ℝ) : K2block094 0 h 2 3 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 3 := rfl
theorem Ke094_0_2_4 (h s : ℝ) : K2E094 0 h s 2 4 = (0:ℝ) := rfl
theorem Kb094_0_2_4 (h : ℝ) : K2block094 0 h 2 4 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 4 := rfl
theorem Ke094_0_2_5 (h s : ℝ) : K2E094 0 h s 2 5 = ((-8:ℝ)) := rfl
theorem Kb094_0_2_5 (h : ℝ) : K2block094 0 h 2 5 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 5 := rfl
theorem Ke094_0_3_0 (h s : ℝ) : K2E094 0 h s 3 0 = (0:ℝ) := rfl
theorem Kb094_0_3_0 (h : ℝ) : K2block094 0 h 3 0 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 0 := rfl
theorem Ke094_0_3_1 (h s : ℝ) : K2E094 0 h s 3 1 = (0:ℝ) := rfl
theorem Kb094_0_3_1 (h : ℝ) : K2block094 0 h 3 1 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 1 := rfl
theorem Ke094_0_3_2 (h s : ℝ) : K2E094 0 h s 3 2 = (0:ℝ) := rfl
theorem Kb094_0_3_2 (h : ℝ) : K2block094 0 h 3 2 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 2 := rfl
theorem Ke094_0_3_3 (h s : ℝ) : K2E094 0 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_0_3_3 (h : ℝ) : K2block094 0 h 3 3 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 3 := rfl
theorem Ke094_0_3_4 (h s : ℝ) : K2E094 0 h s 3 4 = (0:ℝ) / (s^2) := rfl
theorem Kb094_0_3_4 (h : ℝ) : K2block094 0 h 3 4 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 4 := rfl
theorem Ke094_0_3_5 (h s : ℝ) : K2E094 0 h s 3 5 = ((4:ℝ)*h) := rfl
theorem Kb094_0_3_5 (h : ℝ) : K2block094 0 h 3 5 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 5 := rfl
theorem Ke094_0_4_0 (h s : ℝ) : K2E094 0 h s 4 0 = (0:ℝ) := rfl
theorem Kb094_0_4_0 (h : ℝ) : K2block094 0 h 4 0 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 0 := rfl
theorem Ke094_0_4_1 (h s : ℝ) : K2E094 0 h s 4 1 = ((-4:ℝ)) / (s^2) := rfl
theorem Kb094_0_4_1 (h : ℝ) : K2block094 0 h 4 1 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 1 := rfl
theorem Ke094_0_4_2 (h s : ℝ) : K2E094 0 h s 4 2 = (0:ℝ) := rfl
theorem Kb094_0_4_2 (h : ℝ) : K2block094 0 h 4 2 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 2 := rfl
theorem Ke094_0_4_3 (h s : ℝ) : K2E094 0 h s 4 3 = (0:ℝ) / (s^2) := rfl
theorem Kb094_0_4_3 (h : ℝ) : K2block094 0 h 4 3 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 3 := rfl
theorem Ke094_0_4_4 (h s : ℝ) : K2E094 0 h s 4 4 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_0_4_4 (h : ℝ) : K2block094 0 h 4 4 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 4 := rfl
theorem Ke094_0_4_5 (h s : ℝ) : K2E094 0 h s 4 5 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_0_4_5 (h : ℝ) : K2block094 0 h 4 5 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 5 := rfl
theorem Ke094_0_5_0 (h s : ℝ) : K2E094 0 h s 5 0 = (0:ℝ) := rfl
theorem Kb094_0_5_0 (h : ℝ) : K2block094 0 h 5 0 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 0 := rfl
theorem Ke094_0_5_1 (h s : ℝ) : K2E094 0 h s 5 1 = (0:ℝ) := rfl
theorem Kb094_0_5_1 (h : ℝ) : K2block094 0 h 5 1 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 1 := rfl
theorem Ke094_0_5_2 (h s : ℝ) : K2E094 0 h s 5 2 = ((-8:ℝ)) := rfl
theorem Kb094_0_5_2 (h : ℝ) : K2block094 0 h 5 2 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 2 := rfl
theorem Ke094_0_5_3 (h s : ℝ) : K2E094 0 h s 5 3 = ((4:ℝ)*h) := rfl
theorem Kb094_0_5_3 (h : ℝ) : K2block094 0 h 5 3 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 3 := rfl
theorem Ke094_0_5_4 (h s : ℝ) : K2E094 0 h s 5 4 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_0_5_4 (h : ℝ) : K2block094 0 h 5 4 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 4 := rfl
theorem Ke094_0_5_5 (h s : ℝ) : K2E094 0 h s 5 5 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem Kb094_0_5_5 (h : ℝ) : K2block094 0 h 5 5 = K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 5 := rfl
theorem Ke094_1_0_0 (h s : ℝ) : K2E094 1 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_1_0_0 (h : ℝ) : K2block094 1 h 0 0 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem Ke094_1_0_1 (h s : ℝ) : K2E094 1 h s 0 1 = (0:ℝ) / (s^2) := rfl
theorem Kb094_1_0_1 (h : ℝ) : K2block094 1 h 0 1 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem Ke094_1_0_2 (h s : ℝ) : K2E094 1 h s 0 2 = ((4:ℝ)*h) := rfl
theorem Kb094_1_0_2 (h : ℝ) : K2block094 1 h 0 2 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 2 := rfl
theorem Ke094_1_0_3 (h s : ℝ) : K2E094 1 h s 0 3 = (0:ℝ) := rfl
theorem Kb094_1_0_3 (h : ℝ) : K2block094 1 h 0 3 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 3 := rfl
theorem Ke094_1_0_4 (h s : ℝ) : K2E094 1 h s 0 4 = (0:ℝ) := rfl
theorem Kb094_1_0_4 (h : ℝ) : K2block094 1 h 0 4 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 4 := rfl
theorem Ke094_1_0_5 (h s : ℝ) : K2E094 1 h s 0 5 = (0:ℝ) := rfl
theorem Kb094_1_0_5 (h : ℝ) : K2block094 1 h 0 5 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 5 := rfl
theorem Ke094_1_1_0 (h s : ℝ) : K2E094 1 h s 1 0 = (0:ℝ) / (s^2) := rfl
theorem Kb094_1_1_0 (h : ℝ) : K2block094 1 h 1 0 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem Ke094_1_1_1 (h s : ℝ) : K2E094 1 h s 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_1_1_1 (h : ℝ) : K2block094 1 h 1 1 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem Ke094_1_1_2 (h s : ℝ) : K2E094 1 h s 1 2 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_1_1_2 (h : ℝ) : K2block094 1 h 1 2 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 2 := rfl
theorem Ke094_1_1_3 (h s : ℝ) : K2E094 1 h s 1 3 = (0:ℝ) := rfl
theorem Kb094_1_1_3 (h : ℝ) : K2block094 1 h 1 3 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 3 := rfl
theorem Ke094_1_1_4 (h s : ℝ) : K2E094 1 h s 1 4 = ((4:ℝ)) / (s^2) := rfl
theorem Kb094_1_1_4 (h : ℝ) : K2block094 1 h 1 4 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 4 := rfl
theorem Ke094_1_1_5 (h s : ℝ) : K2E094 1 h s 1 5 = (0:ℝ) := rfl
theorem Kb094_1_1_5 (h : ℝ) : K2block094 1 h 1 5 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 5 := rfl
theorem Ke094_1_2_0 (h s : ℝ) : K2E094 1 h s 2 0 = ((4:ℝ)*h) := rfl
theorem Kb094_1_2_0 (h : ℝ) : K2block094 1 h 2 0 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 0 := rfl
theorem Ke094_1_2_1 (h s : ℝ) : K2E094 1 h s 2 1 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_1_2_1 (h : ℝ) : K2block094 1 h 2 1 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 1 := rfl
theorem Ke094_1_2_2 (h s : ℝ) : K2E094 1 h s 2 2 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem Kb094_1_2_2 (h : ℝ) : K2block094 1 h 2 2 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 2 := rfl
theorem Ke094_1_2_3 (h s : ℝ) : K2E094 1 h s 2 3 = (0:ℝ) := rfl
theorem Kb094_1_2_3 (h : ℝ) : K2block094 1 h 2 3 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 3 := rfl
theorem Ke094_1_2_4 (h s : ℝ) : K2E094 1 h s 2 4 = (0:ℝ) := rfl
theorem Kb094_1_2_4 (h : ℝ) : K2block094 1 h 2 4 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 4 := rfl
theorem Ke094_1_2_5 (h s : ℝ) : K2E094 1 h s 2 5 = ((8:ℝ)) := rfl
theorem Kb094_1_2_5 (h : ℝ) : K2block094 1 h 2 5 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 5 := rfl
theorem Ke094_1_3_0 (h s : ℝ) : K2E094 1 h s 3 0 = (0:ℝ) := rfl
theorem Kb094_1_3_0 (h : ℝ) : K2block094 1 h 3 0 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 0 := rfl
theorem Ke094_1_3_1 (h s : ℝ) : K2E094 1 h s 3 1 = (0:ℝ) := rfl
theorem Kb094_1_3_1 (h : ℝ) : K2block094 1 h 3 1 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 1 := rfl
theorem Ke094_1_3_2 (h s : ℝ) : K2E094 1 h s 3 2 = (0:ℝ) := rfl
theorem Kb094_1_3_2 (h : ℝ) : K2block094 1 h 3 2 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 2 := rfl
theorem Ke094_1_3_3 (h s : ℝ) : K2E094 1 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_1_3_3 (h : ℝ) : K2block094 1 h 3 3 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 3 := rfl
theorem Ke094_1_3_4 (h s : ℝ) : K2E094 1 h s 3 4 = (0:ℝ) / (s^2) := rfl
theorem Kb094_1_3_4 (h : ℝ) : K2block094 1 h 3 4 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 4 := rfl
theorem Ke094_1_3_5 (h s : ℝ) : K2E094 1 h s 3 5 = ((-4:ℝ)*h) := rfl
theorem Kb094_1_3_5 (h : ℝ) : K2block094 1 h 3 5 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 5 := rfl
theorem Ke094_1_4_0 (h s : ℝ) : K2E094 1 h s 4 0 = (0:ℝ) := rfl
theorem Kb094_1_4_0 (h : ℝ) : K2block094 1 h 4 0 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 0 := rfl
theorem Ke094_1_4_1 (h s : ℝ) : K2E094 1 h s 4 1 = ((4:ℝ)) / (s^2) := rfl
theorem Kb094_1_4_1 (h : ℝ) : K2block094 1 h 4 1 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 1 := rfl
theorem Ke094_1_4_2 (h s : ℝ) : K2E094 1 h s 4 2 = (0:ℝ) := rfl
theorem Kb094_1_4_2 (h : ℝ) : K2block094 1 h 4 2 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 2 := rfl
theorem Ke094_1_4_3 (h s : ℝ) : K2E094 1 h s 4 3 = (0:ℝ) / (s^2) := rfl
theorem Kb094_1_4_3 (h : ℝ) : K2block094 1 h 4 3 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 3 := rfl
theorem Ke094_1_4_4 (h s : ℝ) : K2E094 1 h s 4 4 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_1_4_4 (h : ℝ) : K2block094 1 h 4 4 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 4 := rfl
theorem Ke094_1_4_5 (h s : ℝ) : K2E094 1 h s 4 5 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_1_4_5 (h : ℝ) : K2block094 1 h 4 5 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 5 := rfl
theorem Ke094_1_5_0 (h s : ℝ) : K2E094 1 h s 5 0 = (0:ℝ) := rfl
theorem Kb094_1_5_0 (h : ℝ) : K2block094 1 h 5 0 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 0 := rfl
theorem Ke094_1_5_1 (h s : ℝ) : K2E094 1 h s 5 1 = (0:ℝ) := rfl
theorem Kb094_1_5_1 (h : ℝ) : K2block094 1 h 5 1 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 1 := rfl
theorem Ke094_1_5_2 (h s : ℝ) : K2E094 1 h s 5 2 = ((8:ℝ)) := rfl
theorem Kb094_1_5_2 (h : ℝ) : K2block094 1 h 5 2 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 2 := rfl
theorem Ke094_1_5_3 (h s : ℝ) : K2E094 1 h s 5 3 = ((-4:ℝ)*h) := rfl
theorem Kb094_1_5_3 (h : ℝ) : K2block094 1 h 5 3 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 3 := rfl
theorem Ke094_1_5_4 (h s : ℝ) : K2E094 1 h s 5 4 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_1_5_4 (h : ℝ) : K2block094 1 h 5 4 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 4 := rfl
theorem Ke094_1_5_5 (h s : ℝ) : K2E094 1 h s 5 5 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem Kb094_1_5_5 (h : ℝ) : K2block094 1 h 5 5 = K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 5 := rfl
theorem Ke094_2_0_0 (h s : ℝ) : K2E094 2 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_2_0_0 (h : ℝ) : K2block094 2 h 0 0 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem Ke094_2_0_1 (h s : ℝ) : K2E094 2 h s 0 1 = ((-4:ℝ)*h) := rfl
theorem Kb094_2_0_1 (h : ℝ) : K2block094 2 h 0 1 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem Ke094_2_0_2 (h s : ℝ) : K2E094 2 h s 0 2 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_2_0_2 (h : ℝ) : K2block094 2 h 0 2 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 2 := rfl
theorem Ke094_2_0_3 (h s : ℝ) : K2E094 2 h s 0 3 = (0:ℝ) := rfl
theorem Kb094_2_0_3 (h : ℝ) : K2block094 2 h 0 3 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 3 := rfl
theorem Ke094_2_0_4 (h s : ℝ) : K2E094 2 h s 0 4 = (0:ℝ) := rfl
theorem Kb094_2_0_4 (h : ℝ) : K2block094 2 h 0 4 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 4 := rfl
theorem Ke094_2_0_5 (h s : ℝ) : K2E094 2 h s 0 5 = (0:ℝ) := rfl
theorem Kb094_2_0_5 (h : ℝ) : K2block094 2 h 0 5 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 5 := rfl
theorem Ke094_2_1_0 (h s : ℝ) : K2E094 2 h s 1 0 = ((-4:ℝ)*h) := rfl
theorem Kb094_2_1_0 (h : ℝ) : K2block094 2 h 1 0 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem Ke094_2_1_1 (h s : ℝ) : K2E094 2 h s 1 1 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_2_1_1 (h : ℝ) : K2block094 2 h 1 1 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem Ke094_2_1_2 (h s : ℝ) : K2E094 2 h s 1 2 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_2_1_2 (h : ℝ) : K2block094 2 h 1 2 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 2 := rfl
theorem Ke094_2_1_3 (h s : ℝ) : K2E094 2 h s 1 3 = (0:ℝ) := rfl
theorem Kb094_2_1_3 (h : ℝ) : K2block094 2 h 1 3 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 3 := rfl
theorem Ke094_2_1_4 (h s : ℝ) : K2E094 2 h s 1 4 = ((8:ℝ)) := rfl
theorem Kb094_2_1_4 (h : ℝ) : K2block094 2 h 1 4 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 4 := rfl
theorem Ke094_2_1_5 (h s : ℝ) : K2E094 2 h s 1 5 = (0:ℝ) := rfl
theorem Kb094_2_1_5 (h : ℝ) : K2block094 2 h 1 5 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 5 := rfl
theorem Ke094_2_2_0 (h s : ℝ) : K2E094 2 h s 2 0 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_2_2_0 (h : ℝ) : K2block094 2 h 2 0 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 0 := rfl
theorem Ke094_2_2_1 (h s : ℝ) : K2E094 2 h s 2 1 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_2_2_1 (h : ℝ) : K2block094 2 h 2 1 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 1 := rfl
theorem Ke094_2_2_2 (h s : ℝ) : K2E094 2 h s 2 2 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_2_2_2 (h : ℝ) : K2block094 2 h 2 2 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 2 := rfl
theorem Ke094_2_2_3 (h s : ℝ) : K2E094 2 h s 2 3 = (0:ℝ) := rfl
theorem Kb094_2_2_3 (h : ℝ) : K2block094 2 h 2 3 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 3 := rfl
theorem Ke094_2_2_4 (h s : ℝ) : K2E094 2 h s 2 4 = (0:ℝ) := rfl
theorem Kb094_2_2_4 (h : ℝ) : K2block094 2 h 2 4 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 4 := rfl
theorem Ke094_2_2_5 (h s : ℝ) : K2E094 2 h s 2 5 = ((-8:ℝ)*h^2) / (s^2) := rfl
theorem Kb094_2_2_5 (h : ℝ) : K2block094 2 h 2 5 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 5 := rfl
theorem Ke094_2_3_0 (h s : ℝ) : K2E094 2 h s 3 0 = (0:ℝ) := rfl
theorem Kb094_2_3_0 (h : ℝ) : K2block094 2 h 3 0 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 0 := rfl
theorem Ke094_2_3_1 (h s : ℝ) : K2E094 2 h s 3 1 = (0:ℝ) := rfl
theorem Kb094_2_3_1 (h : ℝ) : K2block094 2 h 3 1 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 1 := rfl
theorem Ke094_2_3_2 (h s : ℝ) : K2E094 2 h s 3 2 = (0:ℝ) := rfl
theorem Kb094_2_3_2 (h : ℝ) : K2block094 2 h 3 2 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 2 := rfl
theorem Ke094_2_3_3 (h s : ℝ) : K2E094 2 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_2_3_3 (h : ℝ) : K2block094 2 h 3 3 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 3 := rfl
theorem Ke094_2_3_4 (h s : ℝ) : K2E094 2 h s 3 4 = ((4:ℝ)*h) := rfl
theorem Kb094_2_3_4 (h : ℝ) : K2block094 2 h 3 4 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 4 := rfl
theorem Ke094_2_3_5 (h s : ℝ) : K2E094 2 h s 3 5 = ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_2_3_5 (h : ℝ) : K2block094 2 h 3 5 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 5 := rfl
theorem Ke094_2_4_0 (h s : ℝ) : K2E094 2 h s 4 0 = (0:ℝ) := rfl
theorem Kb094_2_4_0 (h : ℝ) : K2block094 2 h 4 0 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 0 := rfl
theorem Ke094_2_4_1 (h s : ℝ) : K2E094 2 h s 4 1 = ((8:ℝ)) := rfl
theorem Kb094_2_4_1 (h : ℝ) : K2block094 2 h 4 1 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 1 := rfl
theorem Ke094_2_4_2 (h s : ℝ) : K2E094 2 h s 4 2 = (0:ℝ) := rfl
theorem Kb094_2_4_2 (h : ℝ) : K2block094 2 h 4 2 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 2 := rfl
theorem Ke094_2_4_3 (h s : ℝ) : K2E094 2 h s 4 3 = ((4:ℝ)*h) := rfl
theorem Kb094_2_4_3 (h : ℝ) : K2block094 2 h 4 3 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 3 := rfl
theorem Ke094_2_4_4 (h s : ℝ) : K2E094 2 h s 4 4 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_2_4_4 (h : ℝ) : K2block094 2 h 4 4 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 4 := rfl
theorem Ke094_2_4_5 (h s : ℝ) : K2E094 2 h s 4 5 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_2_4_5 (h : ℝ) : K2block094 2 h 4 5 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 5 := rfl
theorem Ke094_2_5_0 (h s : ℝ) : K2E094 2 h s 5 0 = (0:ℝ) := rfl
theorem Kb094_2_5_0 (h : ℝ) : K2block094 2 h 5 0 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 0 := rfl
theorem Ke094_2_5_1 (h s : ℝ) : K2E094 2 h s 5 1 = (0:ℝ) := rfl
theorem Kb094_2_5_1 (h : ℝ) : K2block094 2 h 5 1 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 1 := rfl
theorem Ke094_2_5_2 (h s : ℝ) : K2E094 2 h s 5 2 = ((-8:ℝ)*h^2) / (s^2) := rfl
theorem Kb094_2_5_2 (h : ℝ) : K2block094 2 h 5 2 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 2 := rfl
theorem Ke094_2_5_3 (h s : ℝ) : K2E094 2 h s 5 3 = ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_2_5_3 (h : ℝ) : K2block094 2 h 5 3 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 3 := rfl
theorem Ke094_2_5_4 (h s : ℝ) : K2E094 2 h s 5 4 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_2_5_4 (h : ℝ) : K2block094 2 h 5 4 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 4 := rfl
theorem Ke094_2_5_5 (h s : ℝ) : K2E094 2 h s 5 5 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_2_5_5 (h : ℝ) : K2block094 2 h 5 5 = K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 5 := rfl
theorem Ke094_3_0_0 (h s : ℝ) : K2E094 3 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_3_0_0 (h : ℝ) : K2block094 3 h 0 0 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem Ke094_3_0_1 (h s : ℝ) : K2E094 3 h s 0 1 = ((4:ℝ)*h) := rfl
theorem Kb094_3_0_1 (h : ℝ) : K2block094 3 h 0 1 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem Ke094_3_0_2 (h s : ℝ) : K2E094 3 h s 0 2 = ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_3_0_2 (h : ℝ) : K2block094 3 h 0 2 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 2 := rfl
theorem Ke094_3_0_3 (h s : ℝ) : K2E094 3 h s 0 3 = (0:ℝ) := rfl
theorem Kb094_3_0_3 (h : ℝ) : K2block094 3 h 0 3 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 3 := rfl
theorem Ke094_3_0_4 (h s : ℝ) : K2E094 3 h s 0 4 = (0:ℝ) := rfl
theorem Kb094_3_0_4 (h : ℝ) : K2block094 3 h 0 4 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 4 := rfl
theorem Ke094_3_0_5 (h s : ℝ) : K2E094 3 h s 0 5 = (0:ℝ) := rfl
theorem Kb094_3_0_5 (h : ℝ) : K2block094 3 h 0 5 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 5 := rfl
theorem Ke094_3_1_0 (h s : ℝ) : K2E094 3 h s 1 0 = ((4:ℝ)*h) := rfl
theorem Kb094_3_1_0 (h : ℝ) : K2block094 3 h 1 0 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem Ke094_3_1_1 (h s : ℝ) : K2E094 3 h s 1 1 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_3_1_1 (h : ℝ) : K2block094 3 h 1 1 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem Ke094_3_1_2 (h s : ℝ) : K2E094 3 h s 1 2 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_3_1_2 (h : ℝ) : K2block094 3 h 1 2 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 2 := rfl
theorem Ke094_3_1_3 (h s : ℝ) : K2E094 3 h s 1 3 = (0:ℝ) := rfl
theorem Kb094_3_1_3 (h : ℝ) : K2block094 3 h 1 3 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 3 := rfl
theorem Ke094_3_1_4 (h s : ℝ) : K2E094 3 h s 1 4 = ((-8:ℝ)) := rfl
theorem Kb094_3_1_4 (h : ℝ) : K2block094 3 h 1 4 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 4 := rfl
theorem Ke094_3_1_5 (h s : ℝ) : K2E094 3 h s 1 5 = (0:ℝ) := rfl
theorem Kb094_3_1_5 (h : ℝ) : K2block094 3 h 1 5 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 5 := rfl
theorem Ke094_3_2_0 (h s : ℝ) : K2E094 3 h s 2 0 = ((-4:ℝ)*s + (-4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_3_2_0 (h : ℝ) : K2block094 3 h 2 0 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 0 := rfl
theorem Ke094_3_2_1 (h s : ℝ) : K2E094 3 h s 2 1 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_3_2_1 (h : ℝ) : K2block094 3 h 2 1 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 1 := rfl
theorem Ke094_3_2_2 (h s : ℝ) : K2E094 3 h s 2 2 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_3_2_2 (h : ℝ) : K2block094 3 h 2 2 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 2 := rfl
theorem Ke094_3_2_3 (h s : ℝ) : K2E094 3 h s 2 3 = (0:ℝ) := rfl
theorem Kb094_3_2_3 (h : ℝ) : K2block094 3 h 2 3 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 3 := rfl
theorem Ke094_3_2_4 (h s : ℝ) : K2E094 3 h s 2 4 = (0:ℝ) := rfl
theorem Kb094_3_2_4 (h : ℝ) : K2block094 3 h 2 4 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 4 := rfl
theorem Ke094_3_2_5 (h s : ℝ) : K2E094 3 h s 2 5 = ((8:ℝ)*h^2) / (s^2) := rfl
theorem Kb094_3_2_5 (h : ℝ) : K2block094 3 h 2 5 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 5 := rfl
theorem Ke094_3_3_0 (h s : ℝ) : K2E094 3 h s 3 0 = (0:ℝ) := rfl
theorem Kb094_3_3_0 (h : ℝ) : K2block094 3 h 3 0 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 0 := rfl
theorem Ke094_3_3_1 (h s : ℝ) : K2E094 3 h s 3 1 = (0:ℝ) := rfl
theorem Kb094_3_3_1 (h : ℝ) : K2block094 3 h 3 1 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 1 := rfl
theorem Ke094_3_3_2 (h s : ℝ) : K2E094 3 h s 3 2 = (0:ℝ) := rfl
theorem Kb094_3_3_2 (h : ℝ) : K2block094 3 h 3 2 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 2 := rfl
theorem Ke094_3_3_3 (h s : ℝ) : K2E094 3 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*s^2) := rfl
theorem Kb094_3_3_3 (h : ℝ) : K2block094 3 h 3 3 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 3 := rfl
theorem Ke094_3_3_4 (h s : ℝ) : K2E094 3 h s 3 4 = ((-4:ℝ)*h) := rfl
theorem Kb094_3_3_4 (h : ℝ) : K2block094 3 h 3 4 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 4 := rfl
theorem Ke094_3_3_5 (h s : ℝ) : K2E094 3 h s 3 5 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_3_3_5 (h : ℝ) : K2block094 3 h 3 5 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 5 := rfl
theorem Ke094_3_4_0 (h s : ℝ) : K2E094 3 h s 4 0 = (0:ℝ) := rfl
theorem Kb094_3_4_0 (h : ℝ) : K2block094 3 h 4 0 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 0 := rfl
theorem Ke094_3_4_1 (h s : ℝ) : K2E094 3 h s 4 1 = ((-8:ℝ)) := rfl
theorem Kb094_3_4_1 (h : ℝ) : K2block094 3 h 4 1 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 1 := rfl
theorem Ke094_3_4_2 (h s : ℝ) : K2E094 3 h s 4 2 = (0:ℝ) := rfl
theorem Kb094_3_4_2 (h : ℝ) : K2block094 3 h 4 2 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 2 := rfl
theorem Ke094_3_4_3 (h s : ℝ) : K2E094 3 h s 4 3 = ((-4:ℝ)*h) := rfl
theorem Kb094_3_4_3 (h : ℝ) : K2block094 3 h 4 3 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 3 := rfl
theorem Ke094_3_4_4 (h s : ℝ) : K2E094 3 h s 4 4 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_3_4_4 (h : ℝ) : K2block094 3 h 4 4 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 4 := rfl
theorem Ke094_3_4_5 (h s : ℝ) : K2E094 3 h s 4 5 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_3_4_5 (h : ℝ) : K2block094 3 h 4 5 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 5 := rfl
theorem Ke094_3_5_0 (h s : ℝ) : K2E094 3 h s 5 0 = (0:ℝ) := rfl
theorem Kb094_3_5_0 (h : ℝ) : K2block094 3 h 5 0 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 0 := rfl
theorem Ke094_3_5_1 (h s : ℝ) : K2E094 3 h s 5 1 = (0:ℝ) := rfl
theorem Kb094_3_5_1 (h : ℝ) : K2block094 3 h 5 1 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 1 := rfl
theorem Ke094_3_5_2 (h s : ℝ) : K2E094 3 h s 5 2 = ((8:ℝ)*h^2) / (s^2) := rfl
theorem Kb094_3_5_2 (h : ℝ) : K2block094 3 h 5 2 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 2 := rfl
theorem Ke094_3_5_3 (h s : ℝ) : K2E094 3 h s 5 3 = ((4:ℝ)*s + (4:ℝ)*h^2*s) / (h^2) := rfl
theorem Kb094_3_5_3 (h : ℝ) : K2block094 3 h 5 3 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 3 := rfl
theorem Ke094_3_5_4 (h s : ℝ) : K2E094 3 h s 5 4 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem Kb094_3_5_4 (h : ℝ) : K2block094 3 h 5 4 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 4 := rfl
theorem Ke094_3_5_5 (h s : ℝ) : K2E094 3 h s 5 5 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem Kb094_3_5_5 (h : ℝ) : K2block094 3 h 5 5 = K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 5 := rfl

/-- Square completion for a symmetric 3x3 form: positive leading principal minors
force nonnegativity.  The identity is division free and closed by `ring`. -/
theorem psd3_of_minors (a b c d e f z0 z1 z2 : ℝ) (ha : 0 < a)
    (hm2 : 0 < a*d - b^2)
    (hm3 : 0 < a*(d*f - e^2) - b*(b*f - c*e) + c*(b*e - c*d)) :
    0 ≤ a*z0^2 + d*z1^2 + f*z2^2 + 2*(b*(z0*z1) + c*(z0*z2) + e*(z1*z2)) := by
  have key : (a*(a*d - b^2)) * (a*z0^2 + d*z1^2 + f*z2^2 + 2*(b*(z0*z1) + c*(z0*z2) + e*(z1*z2)))
      = (a*d - b^2)*(a*z0 + b*z1 + c*z2)^2 + ((a*d - b^2)*z1 + (a*e - b*c)*z2)^2
        + a*(a*(d*f - e^2) - b*(b*f - c*e) + c*(b*e - c*d))*z2^2 := by ring
  have hprod : 0 < a*(a*d - b^2) := mul_pos ha hm2
  have hrhs : 0 ≤ (a*d - b^2)*(a*z0 + b*z1 + c*z2)^2 + ((a*d - b^2)*z1 + (a*e - b*c)*z2)^2
        + a*(a*(d*f - e^2) - b*(b*f - c*e) + c*(b*e - c*d))*z2^2 := by
    have t1 : 0 ≤ (a*d - b^2)*(a*z0 + b*z1 + c*z2)^2 := mul_nonneg hm2.le (sq_nonneg _)
    have t2 : 0 ≤ ((a*d - b^2)*z1 + (a*e - b*c)*z2)^2 := sq_nonneg _
    have t3 : 0 ≤ a*(a*(d*f - e^2) - b*(b*f - c*e) + c*(b*e - c*d))*z2^2 :=
      mul_nonneg (mul_nonneg ha.le hm3.le) (sq_nonneg _)
    linarith
  nlinarith [key, hprod, hrhs]

theorem clr094_0_0_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_0_0_0]
  try field_simp
  all_goals ring1

theorem clr094_0_0_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 0 1 = (0:ℝ) := by
  rw [Ke094_0_0_1]
  try field_simp
  all_goals ring1

theorem clr094_0_0_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 0 2 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_0_0_2]
  try field_simp
  all_goals ring1

theorem clr094_0_0_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 0 3 = (0:ℝ) := by
  rw [Ke094_0_0_3]
  try field_simp
  all_goals ring1

theorem clr094_0_0_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 0 4 = (0:ℝ) := by
  rw [Ke094_0_0_4]
  try field_simp
  all_goals ring1

theorem clr094_0_0_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 0 5 = (0:ℝ) := by
  rw [Ke094_0_0_5]
  try field_simp
  all_goals ring1

theorem clr094_0_1_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 1 0 = (0:ℝ) := by
  rw [Ke094_0_1_0]
  try field_simp
  all_goals ring1

theorem clr094_0_1_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 1 1 = ((2:ℝ) + (3:ℝ)*h^2) := by
  rw [Ke094_0_1_1]
  try field_simp
  all_goals ring1

theorem clr094_0_1_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 1 2 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_0_1_2]
  try field_simp
  all_goals ring1

theorem clr094_0_1_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 1 3 = (0:ℝ) := by
  rw [Ke094_0_1_3]
  try field_simp
  all_goals ring1

theorem clr094_0_1_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 1 4 = ((-4:ℝ)*h^2) := by
  rw [Ke094_0_1_4]
  try field_simp
  all_goals ring1

theorem clr094_0_1_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 1 5 = (0:ℝ) := by
  rw [Ke094_0_1_5]
  try field_simp
  all_goals ring1

theorem clr094_0_2_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 2 0 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_0_2_0]
  try field_simp
  all_goals ring1

theorem clr094_0_2_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 2 1 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_0_2_1]
  try field_simp
  all_goals ring1

theorem clr094_0_2_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 2 2 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) := by
  rw [Ke094_0_2_2]
  try field_simp
  all_goals ring1

theorem clr094_0_2_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 2 3 = (0:ℝ) := by
  rw [Ke094_0_2_3]
  try field_simp
  all_goals ring1

theorem clr094_0_2_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 2 4 = (0:ℝ) := by
  rw [Ke094_0_2_4]
  try field_simp
  all_goals ring1

theorem clr094_0_2_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 2 5 = ((-8:ℝ)*h^2*s^2) := by
  rw [Ke094_0_2_5]
  try field_simp
  all_goals ring1

theorem clr094_0_3_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 3 0 = (0:ℝ) := by
  rw [Ke094_0_3_0]
  try field_simp
  all_goals ring1

theorem clr094_0_3_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 3 1 = (0:ℝ) := by
  rw [Ke094_0_3_1]
  try field_simp
  all_goals ring1

theorem clr094_0_3_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 3 2 = (0:ℝ) := by
  rw [Ke094_0_3_2]
  try field_simp
  all_goals ring1

theorem clr094_0_3_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_0_3_3]
  try field_simp
  all_goals ring1

theorem clr094_0_3_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 3 4 = (0:ℝ) := by
  rw [Ke094_0_3_4]
  try field_simp
  all_goals ring1

theorem clr094_0_3_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 3 5 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_0_3_5]
  try field_simp
  all_goals ring1

theorem clr094_0_4_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 4 0 = (0:ℝ) := by
  rw [Ke094_0_4_0]
  try field_simp
  all_goals ring1

theorem clr094_0_4_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 4 1 = ((-4:ℝ)*h^2) := by
  rw [Ke094_0_4_1]
  try field_simp
  all_goals ring1

theorem clr094_0_4_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 4 2 = (0:ℝ) := by
  rw [Ke094_0_4_2]
  try field_simp
  all_goals ring1

theorem clr094_0_4_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 4 3 = (0:ℝ) := by
  rw [Ke094_0_4_3]
  try field_simp
  all_goals ring1

theorem clr094_0_4_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 4 4 = ((2:ℝ) + (3:ℝ)*h^2) := by
  rw [Ke094_0_4_4]
  try field_simp
  all_goals ring1

theorem clr094_0_4_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 4 5 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_0_4_5]
  try field_simp
  all_goals ring1

theorem clr094_0_5_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 5 0 = (0:ℝ) := by
  rw [Ke094_0_5_0]
  try field_simp
  all_goals ring1

theorem clr094_0_5_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 5 1 = (0:ℝ) := by
  rw [Ke094_0_5_1]
  try field_simp
  all_goals ring1

theorem clr094_0_5_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 5 2 = ((-8:ℝ)*h^2*s^2) := by
  rw [Ke094_0_5_2]
  try field_simp
  all_goals ring1

theorem clr094_0_5_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 5 3 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_0_5_3]
  try field_simp
  all_goals ring1

theorem clr094_0_5_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 5 4 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_0_5_4]
  try field_simp
  all_goals ring1

theorem clr094_0_5_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 0 h s 5 5 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) := by
  rw [Ke094_0_5_5]
  try field_simp
  all_goals ring1

/-- Split identity for block B1: `4 h^2 s^2 * v^T K v` is the sum of the two
cleared three dimensional forms.  Proved by exact linear combination with `s^2 = 1 - h^2`. -/
theorem split094_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (hs2 : s^2 = 1 - h^2)
    (v : Fin 6 → ℝ) :
    4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 0 h s 0 0 * v 0 + v 0 * K2E094 0 h s 0 1 * v 1 + v 0 * K2E094 0 h s 0 2 * v 2 + v 0 * K2E094 0 h s 0 3 * v 3 + v 0 * K2E094 0 h s 0 4 * v 4 + v 0 * K2E094 0 h s 0 5 * v 5 + v 1 * K2E094 0 h s 1 0 * v 0 + v 1 * K2E094 0 h s 1 1 * v 1 + v 1 * K2E094 0 h s 1 2 * v 2 + v 1 * K2E094 0 h s 1 3 * v 3 + v 1 * K2E094 0 h s 1 4 * v 4 + v 1 * K2E094 0 h s 1 5 * v 5 + v 2 * K2E094 0 h s 2 0 * v 0 + v 2 * K2E094 0 h s 2 1 * v 1 + v 2 * K2E094 0 h s 2 2 * v 2 + v 2 * K2E094 0 h s 2 3 * v 3 + v 2 * K2E094 0 h s 2 4 * v 4 + v 2 * K2E094 0 h s 2 5 * v 5 + v 3 * K2E094 0 h s 3 0 * v 0 + v 3 * K2E094 0 h s 3 1 * v 1 + v 3 * K2E094 0 h s 3 2 * v 2 + v 3 * K2E094 0 h s 3 3 * v 3 + v 3 * K2E094 0 h s 3 4 * v 4 + v 3 * K2E094 0 h s 3 5 * v 5 + v 4 * K2E094 0 h s 4 0 * v 0 + v 4 * K2E094 0 h s 4 1 * v 1 + v 4 * K2E094 0 h s 4 2 * v 2 + v 4 * K2E094 0 h s 4 3 * v 3 + v 4 * K2E094 0 h s 4 4 * v 4 + v 4 * K2E094 0 h s 4 5 * v 5 + v 5 * K2E094 0 h s 5 0 * v 0 + v 5 * K2E094 0 h s 5 1 * v 1 + v 5 * K2E094 0 h s 5 2 * v 2 + v 5 * K2E094 0 h s 5 3 * v 3 + v 5 * K2E094 0 h s 5 4 * v 4 + v 5 * K2E094 0 h s 5 5 * v 5) = (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*(v 1 - v 4)^2 + ((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6)*((v 2 - v 5)*s)^2 + 2*((0:ℝ)*(((v 0 + v 3)*h*s)*(v 1 - v 4)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 - v 4)*((v 2 - v 5)*s)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*(v 1 + v 4)^2 + ((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((v 2 + v 5)*s)^2 + 2*((0:ℝ)*(((v 0 - v 3)*h*s)*(v 1 + v 4)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 + v 4)*((v 2 + v 5)*s)))) := by
  have e0 : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 0 h s 0 0 * v 0 + v 0 * K2E094 0 h s 0 1 * v 1 + v 0 * K2E094 0 h s 0 2 * v 2 + v 0 * K2E094 0 h s 0 3 * v 3 + v 0 * K2E094 0 h s 0 4 * v 4 + v 0 * K2E094 0 h s 0 5 * v 5 + v 1 * K2E094 0 h s 1 0 * v 0 + v 1 * K2E094 0 h s 1 1 * v 1 + v 1 * K2E094 0 h s 1 2 * v 2 + v 1 * K2E094 0 h s 1 3 * v 3 + v 1 * K2E094 0 h s 1 4 * v 4 + v 1 * K2E094 0 h s 1 5 * v 5 + v 2 * K2E094 0 h s 2 0 * v 0 + v 2 * K2E094 0 h s 2 1 * v 1 + v 2 * K2E094 0 h s 2 2 * v 2 + v 2 * K2E094 0 h s 2 3 * v 3 + v 2 * K2E094 0 h s 2 4 * v 4 + v 2 * K2E094 0 h s 2 5 * v 5 + v 3 * K2E094 0 h s 3 0 * v 0 + v 3 * K2E094 0 h s 3 1 * v 1 + v 3 * K2E094 0 h s 3 2 * v 2 + v 3 * K2E094 0 h s 3 3 * v 3 + v 3 * K2E094 0 h s 3 4 * v 4 + v 3 * K2E094 0 h s 3 5 * v 5 + v 4 * K2E094 0 h s 4 0 * v 0 + v 4 * K2E094 0 h s 4 1 * v 1 + v 4 * K2E094 0 h s 4 2 * v 2 + v 4 * K2E094 0 h s 4 3 * v 3 + v 4 * K2E094 0 h s 4 4 * v 4 + v 4 * K2E094 0 h s 4 5 * v 5 + v 5 * K2E094 0 h s 5 0 * v 0 + v 5 * K2E094 0 h s 5 1 * v 1 + v 5 * K2E094 0 h s 5 2 * v 2 + v 5 * K2E094 0 h s 5 3 * v 3 + v 5 * K2E094 0 h s 5 4 * v 4 + v 5 * K2E094 0 h s 5 5 * v 5) = 4*(h^2*s^2)*(v 0 * (h^2*s^2 * K2E094 0 h s 0 0) * v 0 + v 0 * (h^2*s^2 * K2E094 0 h s 0 1) * v 1 + v 0 * (h^2*s^2 * K2E094 0 h s 0 2) * v 2 + v 0 * (h^2*s^2 * K2E094 0 h s 0 3) * v 3 + v 0 * (h^2*s^2 * K2E094 0 h s 0 4) * v 4 + v 0 * (h^2*s^2 * K2E094 0 h s 0 5) * v 5 + v 1 * (h^2*s^2 * K2E094 0 h s 1 0) * v 0 + v 1 * (h^2*s^2 * K2E094 0 h s 1 1) * v 1 + v 1 * (h^2*s^2 * K2E094 0 h s 1 2) * v 2 + v 1 * (h^2*s^2 * K2E094 0 h s 1 3) * v 3 + v 1 * (h^2*s^2 * K2E094 0 h s 1 4) * v 4 + v 1 * (h^2*s^2 * K2E094 0 h s 1 5) * v 5 + v 2 * (h^2*s^2 * K2E094 0 h s 2 0) * v 0 + v 2 * (h^2*s^2 * K2E094 0 h s 2 1) * v 1 + v 2 * (h^2*s^2 * K2E094 0 h s 2 2) * v 2 + v 2 * (h^2*s^2 * K2E094 0 h s 2 3) * v 3 + v 2 * (h^2*s^2 * K2E094 0 h s 2 4) * v 4 + v 2 * (h^2*s^2 * K2E094 0 h s 2 5) * v 5 + v 3 * (h^2*s^2 * K2E094 0 h s 3 0) * v 0 + v 3 * (h^2*s^2 * K2E094 0 h s 3 1) * v 1 + v 3 * (h^2*s^2 * K2E094 0 h s 3 2) * v 2 + v 3 * (h^2*s^2 * K2E094 0 h s 3 3) * v 3 + v 3 * (h^2*s^2 * K2E094 0 h s 3 4) * v 4 + v 3 * (h^2*s^2 * K2E094 0 h s 3 5) * v 5 + v 4 * (h^2*s^2 * K2E094 0 h s 4 0) * v 0 + v 4 * (h^2*s^2 * K2E094 0 h s 4 1) * v 1 + v 4 * (h^2*s^2 * K2E094 0 h s 4 2) * v 2 + v 4 * (h^2*s^2 * K2E094 0 h s 4 3) * v 3 + v 4 * (h^2*s^2 * K2E094 0 h s 4 4) * v 4 + v 4 * (h^2*s^2 * K2E094 0 h s 4 5) * v 5 + v 5 * (h^2*s^2 * K2E094 0 h s 5 0) * v 0 + v 5 * (h^2*s^2 * K2E094 0 h s 5 1) * v 1 + v 5 * (h^2*s^2 * K2E094 0 h s 5 2) * v 2 + v 5 * (h^2*s^2 * K2E094 0 h s 5 3) * v 3 + v 5 * (h^2*s^2 * K2E094 0 h s 5 4) * v 4 + v 5 * (h^2*s^2 * K2E094 0 h s 5 5) * v 5) := by ring
  rw [e0, clr094_0_0_0 h s hh hs, clr094_0_0_1 h s hh hs, clr094_0_0_2 h s hh hs, clr094_0_0_3 h s hh hs, clr094_0_0_4 h s hh hs, clr094_0_0_5 h s hh hs, clr094_0_1_0 h s hh hs, clr094_0_1_1 h s hh hs, clr094_0_1_2 h s hh hs, clr094_0_1_3 h s hh hs, clr094_0_1_4 h s hh hs, clr094_0_1_5 h s hh hs, clr094_0_2_0 h s hh hs, clr094_0_2_1 h s hh hs, clr094_0_2_2 h s hh hs, clr094_0_2_3 h s hh hs, clr094_0_2_4 h s hh hs, clr094_0_2_5 h s hh hs, clr094_0_3_0 h s hh hs, clr094_0_3_1 h s hh hs, clr094_0_3_2 h s hh hs, clr094_0_3_3 h s hh hs, clr094_0_3_4 h s hh hs, clr094_0_3_5 h s hh hs, clr094_0_4_0 h s hh hs, clr094_0_4_1 h s hh hs, clr094_0_4_2 h s hh hs, clr094_0_4_3 h s hh hs, clr094_0_4_4 h s hh hs, clr094_0_4_5 h s hh hs, clr094_0_5_0 h s hh hs, clr094_0_5_1 h s hh hs, clr094_0_5_2 h s hh hs, clr094_0_5_3 h s hh hs, clr094_0_5_4 h s hh hs, clr094_0_5_5 h s hh hs]
  linear_combination (v 0 * v 2 * ((-32:ℝ)*h^5*s^2) + v 1 * v 1 * ((8:ℝ)*h^2 + (12:ℝ)*h^4) + v 1 * v 2 * ((32:ℝ)*h^2*s + (32:ℝ)*h^2*s^3 + (32:ℝ)*h^4*s^3 + (-32:ℝ)*h^6*s) + v 1 * v 4 * ((-32:ℝ)*h^4) + v 2 * v 5 * ((-64:ℝ)*h^4*s^2) + v 3 * v 5 * ((32:ℝ)*h^5*s^2) + v 4 * v 4 * ((8:ℝ)*h^2 + (12:ℝ)*h^4) + v 4 * v 5 * ((32:ℝ)*h^2*s + (32:ℝ)*h^2*s^3 + (32:ℝ)*h^4*s^3 + (-32:ℝ)*h^6*s)) * hs2

/-- Nonnegativity of block B1 in the free variables (h, s). -/
theorem blockgen094_0 (h s : ℝ) (h0 : 0 < h) (h1 : h < 1) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 6 → ℝ) :
    0 ≤ v 0 * K2E094 0 h s 0 0 * v 0 + v 0 * K2E094 0 h s 0 1 * v 1 + v 0 * K2E094 0 h s 0 2 * v 2 + v 0 * K2E094 0 h s 0 3 * v 3 + v 0 * K2E094 0 h s 0 4 * v 4 + v 0 * K2E094 0 h s 0 5 * v 5 + v 1 * K2E094 0 h s 1 0 * v 0 + v 1 * K2E094 0 h s 1 1 * v 1 + v 1 * K2E094 0 h s 1 2 * v 2 + v 1 * K2E094 0 h s 1 3 * v 3 + v 1 * K2E094 0 h s 1 4 * v 4 + v 1 * K2E094 0 h s 1 5 * v 5 + v 2 * K2E094 0 h s 2 0 * v 0 + v 2 * K2E094 0 h s 2 1 * v 1 + v 2 * K2E094 0 h s 2 2 * v 2 + v 2 * K2E094 0 h s 2 3 * v 3 + v 2 * K2E094 0 h s 2 4 * v 4 + v 2 * K2E094 0 h s 2 5 * v 5 + v 3 * K2E094 0 h s 3 0 * v 0 + v 3 * K2E094 0 h s 3 1 * v 1 + v 3 * K2E094 0 h s 3 2 * v 2 + v 3 * K2E094 0 h s 3 3 * v 3 + v 3 * K2E094 0 h s 3 4 * v 4 + v 3 * K2E094 0 h s 3 5 * v 5 + v 4 * K2E094 0 h s 4 0 * v 0 + v 4 * K2E094 0 h s 4 1 * v 1 + v 4 * K2E094 0 h s 4 2 * v 2 + v 4 * K2E094 0 h s 4 3 * v 3 + v 4 * K2E094 0 h s 4 4 * v 4 + v 4 * K2E094 0 h s 4 5 * v 5 + v 5 * K2E094 0 h s 5 0 * v 0 + v 5 * K2E094 0 h s 5 1 * v 1 + v 5 * K2E094 0 h s 5 2 * v 2 + v 5 * K2E094 0 h s 5 3 * v 3 + v 5 * K2E094 0 h s 5 4 * v 4 + v 5 * K2E094 0 h s 5 5 * v 5 := by
  have hx0 : (0:ℝ) < h^2 := pow_pos h0 2
  have hx1 : h^2 < 1 := by nlinarith
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have h1p : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B1_p_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6) - (0:ℝ)^2 := by
    have hq := minor_B1_p_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6) - (0:ℝ)^2 = ((16:ℝ)*(h ^ 2) + (56:ℝ)*(h ^ 2)^2 + (-16:ℝ)*(h ^ 2)^3 + (-56:ℝ)*(h ^ 2)^4) := by ring
    rw [ee]; exact hq
  have h3p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)) := by
    have hq := minor_B1_p_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)) = ((1536:ℝ)*(h ^ 2)^3 + (1472:ℝ)*(h ^ 2)^4 + (-3648:ℝ)*(h ^ 2)^5 + (-1856:ℝ)*(h ^ 2)^6 + (4032:ℝ)*(h ^ 2)^7 + (-2176:ℝ)*(h ^ 2)^8 + (640:ℝ)*(h ^ 2)^9) := by ring
    rw [ee]; exact hq
  have h1m : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B1_m_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6) - (0:ℝ)^2 := by
    have hq := minor_B1_m_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6) - (0:ℝ)^2 = ((16:ℝ)*(h ^ 2) + (-8:ℝ)*(h ^ 2)^2 + (-16:ℝ)*(h ^ 2)^3 + (8:ℝ)*(h ^ 2)^4) := by ring
    rw [ee]; exact hq
  have h3m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)) := by
    have hq := minor_B1_m_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)) = ((704:ℝ)*(h ^ 2)^4 + (-832:ℝ)*(h ^ 2)^5 + (-64:ℝ)*(h ^ 2)^6 + (-320:ℝ)*(h ^ 2)^7 + (896:ℝ)*(h ^ 2)^8 + (-384:ℝ)*(h ^ 2)^9) := by ring
    rw [ee]; exact hq
  have hrhs : 0 ≤ (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*(v 1 - v 4)^2 + ((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6)*((v 2 - v 5)*s)^2 + 2*((0:ℝ)*(((v 0 + v 3)*h*s)*(v 1 - v 4)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 - v 4)*((v 2 - v 5)*s)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*(v 1 + v 4)^2 + ((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((v 2 + v 5)*s)^2 + 2*((0:ℝ)*(((v 0 - v 3)*h*s)*(v 1 + v 4)) + ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 + v 4)*((v 2 + v 5)*s)))) :=
    add_nonneg (psd3_of_minors _ _ _ _ _ _ _ _ _ h1p h2p h3p)
      (psd3_of_minors _ _ _ _ _ _ _ _ _ h1m h2m h3m)
  have hsplit := split094_0 h s hh hs hs2 v
  have hpos : (0:ℝ) < 4*(h^2*s^2)*(h^2*s^2) :=
    mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))
  rcases le_or_lt 0 (v 0 * K2E094 0 h s 0 0 * v 0 + v 0 * K2E094 0 h s 0 1 * v 1 + v 0 * K2E094 0 h s 0 2 * v 2 + v 0 * K2E094 0 h s 0 3 * v 3 + v 0 * K2E094 0 h s 0 4 * v 4 + v 0 * K2E094 0 h s 0 5 * v 5 + v 1 * K2E094 0 h s 1 0 * v 0 + v 1 * K2E094 0 h s 1 1 * v 1 + v 1 * K2E094 0 h s 1 2 * v 2 + v 1 * K2E094 0 h s 1 3 * v 3 + v 1 * K2E094 0 h s 1 4 * v 4 + v 1 * K2E094 0 h s 1 5 * v 5 + v 2 * K2E094 0 h s 2 0 * v 0 + v 2 * K2E094 0 h s 2 1 * v 1 + v 2 * K2E094 0 h s 2 2 * v 2 + v 2 * K2E094 0 h s 2 3 * v 3 + v 2 * K2E094 0 h s 2 4 * v 4 + v 2 * K2E094 0 h s 2 5 * v 5 + v 3 * K2E094 0 h s 3 0 * v 0 + v 3 * K2E094 0 h s 3 1 * v 1 + v 3 * K2E094 0 h s 3 2 * v 2 + v 3 * K2E094 0 h s 3 3 * v 3 + v 3 * K2E094 0 h s 3 4 * v 4 + v 3 * K2E094 0 h s 3 5 * v 5 + v 4 * K2E094 0 h s 4 0 * v 0 + v 4 * K2E094 0 h s 4 1 * v 1 + v 4 * K2E094 0 h s 4 2 * v 2 + v 4 * K2E094 0 h s 4 3 * v 3 + v 4 * K2E094 0 h s 4 4 * v 4 + v 4 * K2E094 0 h s 4 5 * v 5 + v 5 * K2E094 0 h s 5 0 * v 0 + v 5 * K2E094 0 h s 5 1 * v 1 + v 5 * K2E094 0 h s 5 2 * v 2 + v 5 * K2E094 0 h s 5 3 * v 3 + v 5 * K2E094 0 h s 5 4 * v 4 + v 5 * K2E094 0 h s 5 5 * v 5) with hg | hg
  · exact hg
  · exfalso
    have hneg : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 0 h s 0 0 * v 0 + v 0 * K2E094 0 h s 0 1 * v 1 + v 0 * K2E094 0 h s 0 2 * v 2 + v 0 * K2E094 0 h s 0 3 * v 3 + v 0 * K2E094 0 h s 0 4 * v 4 + v 0 * K2E094 0 h s 0 5 * v 5 + v 1 * K2E094 0 h s 1 0 * v 0 + v 1 * K2E094 0 h s 1 1 * v 1 + v 1 * K2E094 0 h s 1 2 * v 2 + v 1 * K2E094 0 h s 1 3 * v 3 + v 1 * K2E094 0 h s 1 4 * v 4 + v 1 * K2E094 0 h s 1 5 * v 5 + v 2 * K2E094 0 h s 2 0 * v 0 + v 2 * K2E094 0 h s 2 1 * v 1 + v 2 * K2E094 0 h s 2 2 * v 2 + v 2 * K2E094 0 h s 2 3 * v 3 + v 2 * K2E094 0 h s 2 4 * v 4 + v 2 * K2E094 0 h s 2 5 * v 5 + v 3 * K2E094 0 h s 3 0 * v 0 + v 3 * K2E094 0 h s 3 1 * v 1 + v 3 * K2E094 0 h s 3 2 * v 2 + v 3 * K2E094 0 h s 3 3 * v 3 + v 3 * K2E094 0 h s 3 4 * v 4 + v 3 * K2E094 0 h s 3 5 * v 5 + v 4 * K2E094 0 h s 4 0 * v 0 + v 4 * K2E094 0 h s 4 1 * v 1 + v 4 * K2E094 0 h s 4 2 * v 2 + v 4 * K2E094 0 h s 4 3 * v 3 + v 4 * K2E094 0 h s 4 4 * v 4 + v 4 * K2E094 0 h s 4 5 * v 5 + v 5 * K2E094 0 h s 5 0 * v 0 + v 5 * K2E094 0 h s 5 1 * v 1 + v 5 * K2E094 0 h s 5 2 * v 2 + v 5 * K2E094 0 h s 5 3 * v 3 + v 5 * K2E094 0 h s 5 4 * v 4 + v 5 * K2E094 0 h s 5 5 * v 5) < 0 := mul_neg_of_pos_of_neg hpos hg
    rw [hsplit] at hneg
    linarith

/-- Nonnegativity of the original raw block B1 on `0 < h < 1`. -/
theorem block094_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 0 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 0 h i j * v j)
      = v 0 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 0 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 2 * v 2 + v 0 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 3 * v 3 + v 0 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 4 * v 4 + v 0 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 5 * v 5 + v 1 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 + v 1 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 2 * v 2 + v 1 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 3 * v 3 + v 1 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 4 * v 4 + v 1 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 1 5 * v 5 + v 2 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 0 * v 0 + v 2 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 1 * v 1 + v 2 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 2 * v 2 + v 2 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 3 * v 3 + v 2 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 4 * v 4 + v 2 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 2 5 * v 5 + v 3 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 0 * v 0 + v 3 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 1 * v 1 + v 3 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 2 * v 2 + v 3 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 3 * v 3 + v 3 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 4 * v 4 + v 3 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 3 5 * v 5 + v 4 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 0 * v 0 + v 4 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 1 * v 1 + v 4 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 2 * v 2 + v 4 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 3 * v 3 + v 4 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 4 * v 4 + v 4 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 4 5 * v 5 + v 5 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 0 * v 0 + v 5 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 1 * v 1 + v 5 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 2 * v 2 + v 5 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 3 * v 3 + v 5 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 4 * v 4 + v 5 * K2E094 0 h (Real.sqrt (1 - h ^ 2)) 5 5 * v 5 := by
    simp only [Fin.sum_univ_six, Kb094_0_0_0, Kb094_0_0_1, Kb094_0_0_2, Kb094_0_0_3, Kb094_0_0_4, Kb094_0_0_5, Kb094_0_1_0, Kb094_0_1_1, Kb094_0_1_2, Kb094_0_1_3, Kb094_0_1_4, Kb094_0_1_5, Kb094_0_2_0, Kb094_0_2_1, Kb094_0_2_2, Kb094_0_2_3, Kb094_0_2_4, Kb094_0_2_5, Kb094_0_3_0, Kb094_0_3_1, Kb094_0_3_2, Kb094_0_3_3, Kb094_0_3_4, Kb094_0_3_5, Kb094_0_4_0, Kb094_0_4_1, Kb094_0_4_2, Kb094_0_4_3, Kb094_0_4_4, Kb094_0_4_5, Kb094_0_5_0, Kb094_0_5_1, Kb094_0_5_2, Kb094_0_5_3, Kb094_0_5_4, Kb094_0_5_5]
    ring1
  rw [hexp]
  exact blockgen094_0 h (Real.sqrt (1 - h ^ 2)) h0 h1 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem clr094_1_0_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_1_0_0]
  try field_simp
  all_goals ring1

theorem clr094_1_0_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 0 1 = (0:ℝ) := by
  rw [Ke094_1_0_1]
  try field_simp
  all_goals ring1

theorem clr094_1_0_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 0 2 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_1_0_2]
  try field_simp
  all_goals ring1

theorem clr094_1_0_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 0 3 = (0:ℝ) := by
  rw [Ke094_1_0_3]
  try field_simp
  all_goals ring1

theorem clr094_1_0_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 0 4 = (0:ℝ) := by
  rw [Ke094_1_0_4]
  try field_simp
  all_goals ring1

theorem clr094_1_0_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 0 5 = (0:ℝ) := by
  rw [Ke094_1_0_5]
  try field_simp
  all_goals ring1

theorem clr094_1_1_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 1 0 = (0:ℝ) := by
  rw [Ke094_1_1_0]
  try field_simp
  all_goals ring1

theorem clr094_1_1_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 1 1 = ((2:ℝ) + (3:ℝ)*h^2) := by
  rw [Ke094_1_1_1]
  try field_simp
  all_goals ring1

theorem clr094_1_1_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 1 2 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_1_1_2]
  try field_simp
  all_goals ring1

theorem clr094_1_1_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 1 3 = (0:ℝ) := by
  rw [Ke094_1_1_3]
  try field_simp
  all_goals ring1

theorem clr094_1_1_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 1 4 = ((4:ℝ)*h^2) := by
  rw [Ke094_1_1_4]
  try field_simp
  all_goals ring1

theorem clr094_1_1_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 1 5 = (0:ℝ) := by
  rw [Ke094_1_1_5]
  try field_simp
  all_goals ring1

theorem clr094_1_2_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 2 0 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_1_2_0]
  try field_simp
  all_goals ring1

theorem clr094_1_2_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 2 1 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_1_2_1]
  try field_simp
  all_goals ring1

theorem clr094_1_2_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 2 2 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) := by
  rw [Ke094_1_2_2]
  try field_simp
  all_goals ring1

theorem clr094_1_2_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 2 3 = (0:ℝ) := by
  rw [Ke094_1_2_3]
  try field_simp
  all_goals ring1

theorem clr094_1_2_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 2 4 = (0:ℝ) := by
  rw [Ke094_1_2_4]
  try field_simp
  all_goals ring1

theorem clr094_1_2_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 2 5 = ((8:ℝ)*h^2*s^2) := by
  rw [Ke094_1_2_5]
  try field_simp
  all_goals ring1

theorem clr094_1_3_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 3 0 = (0:ℝ) := by
  rw [Ke094_1_3_0]
  try field_simp
  all_goals ring1

theorem clr094_1_3_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 3 1 = (0:ℝ) := by
  rw [Ke094_1_3_1]
  try field_simp
  all_goals ring1

theorem clr094_1_3_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 3 2 = (0:ℝ) := by
  rw [Ke094_1_3_2]
  try field_simp
  all_goals ring1

theorem clr094_1_3_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_1_3_3]
  try field_simp
  all_goals ring1

theorem clr094_1_3_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 3 4 = (0:ℝ) := by
  rw [Ke094_1_3_4]
  try field_simp
  all_goals ring1

theorem clr094_1_3_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 3 5 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_1_3_5]
  try field_simp
  all_goals ring1

theorem clr094_1_4_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 4 0 = (0:ℝ) := by
  rw [Ke094_1_4_0]
  try field_simp
  all_goals ring1

theorem clr094_1_4_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 4 1 = ((4:ℝ)*h^2) := by
  rw [Ke094_1_4_1]
  try field_simp
  all_goals ring1

theorem clr094_1_4_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 4 2 = (0:ℝ) := by
  rw [Ke094_1_4_2]
  try field_simp
  all_goals ring1

theorem clr094_1_4_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 4 3 = (0:ℝ) := by
  rw [Ke094_1_4_3]
  try field_simp
  all_goals ring1

theorem clr094_1_4_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 4 4 = ((2:ℝ) + (3:ℝ)*h^2) := by
  rw [Ke094_1_4_4]
  try field_simp
  all_goals ring1

theorem clr094_1_4_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 4 5 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_1_4_5]
  try field_simp
  all_goals ring1

theorem clr094_1_5_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 5 0 = (0:ℝ) := by
  rw [Ke094_1_5_0]
  try field_simp
  all_goals ring1

theorem clr094_1_5_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 5 1 = (0:ℝ) := by
  rw [Ke094_1_5_1]
  try field_simp
  all_goals ring1

theorem clr094_1_5_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 5 2 = ((8:ℝ)*h^2*s^2) := by
  rw [Ke094_1_5_2]
  try field_simp
  all_goals ring1

theorem clr094_1_5_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 5 3 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_1_5_3]
  try field_simp
  all_goals ring1

theorem clr094_1_5_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 5 4 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_1_5_4]
  try field_simp
  all_goals ring1

theorem clr094_1_5_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 1 h s 5 5 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) := by
  rw [Ke094_1_5_5]
  try field_simp
  all_goals ring1

/-- Split identity for block B2: `4 h^2 s^2 * v^T K v` is the sum of the two
cleared three dimensional forms.  Proved by exact linear combination with `s^2 = 1 - h^2`. -/
theorem split094_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (hs2 : s^2 = 1 - h^2)
    (v : Fin 6 → ℝ) :
    4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 1 h s 0 0 * v 0 + v 0 * K2E094 1 h s 0 1 * v 1 + v 0 * K2E094 1 h s 0 2 * v 2 + v 0 * K2E094 1 h s 0 3 * v 3 + v 0 * K2E094 1 h s 0 4 * v 4 + v 0 * K2E094 1 h s 0 5 * v 5 + v 1 * K2E094 1 h s 1 0 * v 0 + v 1 * K2E094 1 h s 1 1 * v 1 + v 1 * K2E094 1 h s 1 2 * v 2 + v 1 * K2E094 1 h s 1 3 * v 3 + v 1 * K2E094 1 h s 1 4 * v 4 + v 1 * K2E094 1 h s 1 5 * v 5 + v 2 * K2E094 1 h s 2 0 * v 0 + v 2 * K2E094 1 h s 2 1 * v 1 + v 2 * K2E094 1 h s 2 2 * v 2 + v 2 * K2E094 1 h s 2 3 * v 3 + v 2 * K2E094 1 h s 2 4 * v 4 + v 2 * K2E094 1 h s 2 5 * v 5 + v 3 * K2E094 1 h s 3 0 * v 0 + v 3 * K2E094 1 h s 3 1 * v 1 + v 3 * K2E094 1 h s 3 2 * v 2 + v 3 * K2E094 1 h s 3 3 * v 3 + v 3 * K2E094 1 h s 3 4 * v 4 + v 3 * K2E094 1 h s 3 5 * v 5 + v 4 * K2E094 1 h s 4 0 * v 0 + v 4 * K2E094 1 h s 4 1 * v 1 + v 4 * K2E094 1 h s 4 2 * v 2 + v 4 * K2E094 1 h s 4 3 * v 3 + v 4 * K2E094 1 h s 4 4 * v 4 + v 4 * K2E094 1 h s 4 5 * v 5 + v 5 * K2E094 1 h s 5 0 * v 0 + v 5 * K2E094 1 h s 5 1 * v 1 + v 5 * K2E094 1 h s 5 2 * v 2 + v 5 * K2E094 1 h s 5 3 * v 3 + v 5 * K2E094 1 h s 5 4 * v 4 + v 5 * K2E094 1 h s 5 5 * v 5) = (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*(v 1 - v 4)^2 + ((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((v 2 - v 5)*s)^2 + 2*((0:ℝ)*(((v 0 + v 3)*h*s)*(v 1 - v 4)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 - v 4)*((v 2 - v 5)*s)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*(v 1 + v 4)^2 + ((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6)*((v 2 + v 5)*s)^2 + 2*((0:ℝ)*(((v 0 - v 3)*h*s)*(v 1 + v 4)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 + v 4)*((v 2 + v 5)*s)))) := by
  have e0 : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 1 h s 0 0 * v 0 + v 0 * K2E094 1 h s 0 1 * v 1 + v 0 * K2E094 1 h s 0 2 * v 2 + v 0 * K2E094 1 h s 0 3 * v 3 + v 0 * K2E094 1 h s 0 4 * v 4 + v 0 * K2E094 1 h s 0 5 * v 5 + v 1 * K2E094 1 h s 1 0 * v 0 + v 1 * K2E094 1 h s 1 1 * v 1 + v 1 * K2E094 1 h s 1 2 * v 2 + v 1 * K2E094 1 h s 1 3 * v 3 + v 1 * K2E094 1 h s 1 4 * v 4 + v 1 * K2E094 1 h s 1 5 * v 5 + v 2 * K2E094 1 h s 2 0 * v 0 + v 2 * K2E094 1 h s 2 1 * v 1 + v 2 * K2E094 1 h s 2 2 * v 2 + v 2 * K2E094 1 h s 2 3 * v 3 + v 2 * K2E094 1 h s 2 4 * v 4 + v 2 * K2E094 1 h s 2 5 * v 5 + v 3 * K2E094 1 h s 3 0 * v 0 + v 3 * K2E094 1 h s 3 1 * v 1 + v 3 * K2E094 1 h s 3 2 * v 2 + v 3 * K2E094 1 h s 3 3 * v 3 + v 3 * K2E094 1 h s 3 4 * v 4 + v 3 * K2E094 1 h s 3 5 * v 5 + v 4 * K2E094 1 h s 4 0 * v 0 + v 4 * K2E094 1 h s 4 1 * v 1 + v 4 * K2E094 1 h s 4 2 * v 2 + v 4 * K2E094 1 h s 4 3 * v 3 + v 4 * K2E094 1 h s 4 4 * v 4 + v 4 * K2E094 1 h s 4 5 * v 5 + v 5 * K2E094 1 h s 5 0 * v 0 + v 5 * K2E094 1 h s 5 1 * v 1 + v 5 * K2E094 1 h s 5 2 * v 2 + v 5 * K2E094 1 h s 5 3 * v 3 + v 5 * K2E094 1 h s 5 4 * v 4 + v 5 * K2E094 1 h s 5 5 * v 5) = 4*(h^2*s^2)*(v 0 * (h^2*s^2 * K2E094 1 h s 0 0) * v 0 + v 0 * (h^2*s^2 * K2E094 1 h s 0 1) * v 1 + v 0 * (h^2*s^2 * K2E094 1 h s 0 2) * v 2 + v 0 * (h^2*s^2 * K2E094 1 h s 0 3) * v 3 + v 0 * (h^2*s^2 * K2E094 1 h s 0 4) * v 4 + v 0 * (h^2*s^2 * K2E094 1 h s 0 5) * v 5 + v 1 * (h^2*s^2 * K2E094 1 h s 1 0) * v 0 + v 1 * (h^2*s^2 * K2E094 1 h s 1 1) * v 1 + v 1 * (h^2*s^2 * K2E094 1 h s 1 2) * v 2 + v 1 * (h^2*s^2 * K2E094 1 h s 1 3) * v 3 + v 1 * (h^2*s^2 * K2E094 1 h s 1 4) * v 4 + v 1 * (h^2*s^2 * K2E094 1 h s 1 5) * v 5 + v 2 * (h^2*s^2 * K2E094 1 h s 2 0) * v 0 + v 2 * (h^2*s^2 * K2E094 1 h s 2 1) * v 1 + v 2 * (h^2*s^2 * K2E094 1 h s 2 2) * v 2 + v 2 * (h^2*s^2 * K2E094 1 h s 2 3) * v 3 + v 2 * (h^2*s^2 * K2E094 1 h s 2 4) * v 4 + v 2 * (h^2*s^2 * K2E094 1 h s 2 5) * v 5 + v 3 * (h^2*s^2 * K2E094 1 h s 3 0) * v 0 + v 3 * (h^2*s^2 * K2E094 1 h s 3 1) * v 1 + v 3 * (h^2*s^2 * K2E094 1 h s 3 2) * v 2 + v 3 * (h^2*s^2 * K2E094 1 h s 3 3) * v 3 + v 3 * (h^2*s^2 * K2E094 1 h s 3 4) * v 4 + v 3 * (h^2*s^2 * K2E094 1 h s 3 5) * v 5 + v 4 * (h^2*s^2 * K2E094 1 h s 4 0) * v 0 + v 4 * (h^2*s^2 * K2E094 1 h s 4 1) * v 1 + v 4 * (h^2*s^2 * K2E094 1 h s 4 2) * v 2 + v 4 * (h^2*s^2 * K2E094 1 h s 4 3) * v 3 + v 4 * (h^2*s^2 * K2E094 1 h s 4 4) * v 4 + v 4 * (h^2*s^2 * K2E094 1 h s 4 5) * v 5 + v 5 * (h^2*s^2 * K2E094 1 h s 5 0) * v 0 + v 5 * (h^2*s^2 * K2E094 1 h s 5 1) * v 1 + v 5 * (h^2*s^2 * K2E094 1 h s 5 2) * v 2 + v 5 * (h^2*s^2 * K2E094 1 h s 5 3) * v 3 + v 5 * (h^2*s^2 * K2E094 1 h s 5 4) * v 4 + v 5 * (h^2*s^2 * K2E094 1 h s 5 5) * v 5) := by ring
  rw [e0, clr094_1_0_0 h s hh hs, clr094_1_0_1 h s hh hs, clr094_1_0_2 h s hh hs, clr094_1_0_3 h s hh hs, clr094_1_0_4 h s hh hs, clr094_1_0_5 h s hh hs, clr094_1_1_0 h s hh hs, clr094_1_1_1 h s hh hs, clr094_1_1_2 h s hh hs, clr094_1_1_3 h s hh hs, clr094_1_1_4 h s hh hs, clr094_1_1_5 h s hh hs, clr094_1_2_0 h s hh hs, clr094_1_2_1 h s hh hs, clr094_1_2_2 h s hh hs, clr094_1_2_3 h s hh hs, clr094_1_2_4 h s hh hs, clr094_1_2_5 h s hh hs, clr094_1_3_0 h s hh hs, clr094_1_3_1 h s hh hs, clr094_1_3_2 h s hh hs, clr094_1_3_3 h s hh hs, clr094_1_3_4 h s hh hs, clr094_1_3_5 h s hh hs, clr094_1_4_0 h s hh hs, clr094_1_4_1 h s hh hs, clr094_1_4_2 h s hh hs, clr094_1_4_3 h s hh hs, clr094_1_4_4 h s hh hs, clr094_1_4_5 h s hh hs, clr094_1_5_0 h s hh hs, clr094_1_5_1 h s hh hs, clr094_1_5_2 h s hh hs, clr094_1_5_3 h s hh hs, clr094_1_5_4 h s hh hs, clr094_1_5_5 h s hh hs]
  linear_combination (v 0 * v 2 * ((32:ℝ)*h^5*s^2) + v 1 * v 1 * ((8:ℝ)*h^2 + (12:ℝ)*h^4) + v 1 * v 2 * ((32:ℝ)*h^2*s + (32:ℝ)*h^2*s^3 + (32:ℝ)*h^4*s^3 + (-32:ℝ)*h^6*s) + v 1 * v 4 * ((32:ℝ)*h^4) + v 2 * v 5 * ((64:ℝ)*h^4*s^2) + v 3 * v 5 * ((-32:ℝ)*h^5*s^2) + v 4 * v 4 * ((8:ℝ)*h^2 + (12:ℝ)*h^4) + v 4 * v 5 * ((32:ℝ)*h^2*s + (32:ℝ)*h^2*s^3 + (32:ℝ)*h^4*s^3 + (-32:ℝ)*h^6*s)) * hs2

/-- Nonnegativity of block B2 in the free variables (h, s). -/
theorem blockgen094_1 (h s : ℝ) (h0 : 0 < h) (h1 : h < 1) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 6 → ℝ) :
    0 ≤ v 0 * K2E094 1 h s 0 0 * v 0 + v 0 * K2E094 1 h s 0 1 * v 1 + v 0 * K2E094 1 h s 0 2 * v 2 + v 0 * K2E094 1 h s 0 3 * v 3 + v 0 * K2E094 1 h s 0 4 * v 4 + v 0 * K2E094 1 h s 0 5 * v 5 + v 1 * K2E094 1 h s 1 0 * v 0 + v 1 * K2E094 1 h s 1 1 * v 1 + v 1 * K2E094 1 h s 1 2 * v 2 + v 1 * K2E094 1 h s 1 3 * v 3 + v 1 * K2E094 1 h s 1 4 * v 4 + v 1 * K2E094 1 h s 1 5 * v 5 + v 2 * K2E094 1 h s 2 0 * v 0 + v 2 * K2E094 1 h s 2 1 * v 1 + v 2 * K2E094 1 h s 2 2 * v 2 + v 2 * K2E094 1 h s 2 3 * v 3 + v 2 * K2E094 1 h s 2 4 * v 4 + v 2 * K2E094 1 h s 2 5 * v 5 + v 3 * K2E094 1 h s 3 0 * v 0 + v 3 * K2E094 1 h s 3 1 * v 1 + v 3 * K2E094 1 h s 3 2 * v 2 + v 3 * K2E094 1 h s 3 3 * v 3 + v 3 * K2E094 1 h s 3 4 * v 4 + v 3 * K2E094 1 h s 3 5 * v 5 + v 4 * K2E094 1 h s 4 0 * v 0 + v 4 * K2E094 1 h s 4 1 * v 1 + v 4 * K2E094 1 h s 4 2 * v 2 + v 4 * K2E094 1 h s 4 3 * v 3 + v 4 * K2E094 1 h s 4 4 * v 4 + v 4 * K2E094 1 h s 4 5 * v 5 + v 5 * K2E094 1 h s 5 0 * v 0 + v 5 * K2E094 1 h s 5 1 * v 1 + v 5 * K2E094 1 h s 5 2 * v 2 + v 5 * K2E094 1 h s 5 3 * v 3 + v 5 * K2E094 1 h s 5 4 * v 4 + v 5 * K2E094 1 h s 5 5 * v 5 := by
  have hx0 : (0:ℝ) < h^2 := pow_pos h0 2
  have hx1 : h^2 < 1 := by nlinarith
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have h1p : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B2_p_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6) - (0:ℝ)^2 := by
    have hq := minor_B2_p_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6) - (0:ℝ)^2 = ((16:ℝ)*(h ^ 2) + (-8:ℝ)*(h ^ 2)^2 + (-16:ℝ)*(h ^ 2)^3 + (8:ℝ)*(h ^ 2)^4) := by ring
    rw [ee]; exact hq
  have h3p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)) := by
    have hq := minor_B2_p_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)) = ((704:ℝ)*(h ^ 2)^4 + (-832:ℝ)*(h ^ 2)^5 + (-64:ℝ)*(h ^ 2)^6 + (-320:ℝ)*(h ^ 2)^7 + (896:ℝ)*(h ^ 2)^8 + (-384:ℝ)*(h ^ 2)^9) := by ring
    rw [ee]; exact hq
  have h1m : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B2_m_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6) - (0:ℝ)^2 := by
    have hq := minor_B2_m_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6) - (0:ℝ)^2 = ((16:ℝ)*(h ^ 2) + (56:ℝ)*(h ^ 2)^2 + (-16:ℝ)*(h ^ 2)^3 + (-56:ℝ)*(h ^ 2)^4) := by ring
    rw [ee]; exact hq
  have h3m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)) := by
    have hq := minor_B2_m_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)^2) - (0:ℝ)*((0:ℝ)*((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((0:ℝ)*((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)) = ((1536:ℝ)*(h ^ 2)^3 + (1472:ℝ)*(h ^ 2)^4 + (-3648:ℝ)*(h ^ 2)^5 + (-1856:ℝ)*(h ^ 2)^6 + (4032:ℝ)*(h ^ 2)^7 + (-2176:ℝ)*(h ^ 2)^8 + (640:ℝ)*(h ^ 2)^9) := by ring
    rw [ee]; exact hq
  have hrhs : 0 ≤ (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((4:ℝ)*h^2 + (-6:ℝ)*h^4 + (2:ℝ)*h^6)*(v 1 - v 4)^2 + ((16:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((v 2 - v 5)*s)^2 + 2*((0:ℝ)*(((v 0 + v 3)*h*s)*(v 1 - v 4)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 - v 4)*((v 2 - v 5)*s)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((4:ℝ)*h^2 + (10:ℝ)*h^4 + (-14:ℝ)*h^6)*(v 1 + v 4)^2 + ((16:ℝ)*h^2 + (24:ℝ)*h^4 + (-24:ℝ)*h^6)*((v 2 + v 5)*s)^2 + 2*((0:ℝ)*(((v 0 - v 3)*h*s)*(v 1 + v 4)) + ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*s)) + ((8:ℝ)*h^2 + (-8:ℝ)*h^4 + (-8:ℝ)*h^6 + (8:ℝ)*h^8)*((v 1 + v 4)*((v 2 + v 5)*s)))) :=
    add_nonneg (psd3_of_minors _ _ _ _ _ _ _ _ _ h1p h2p h3p)
      (psd3_of_minors _ _ _ _ _ _ _ _ _ h1m h2m h3m)
  have hsplit := split094_1 h s hh hs hs2 v
  have hpos : (0:ℝ) < 4*(h^2*s^2)*(h^2*s^2) :=
    mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))
  rcases le_or_lt 0 (v 0 * K2E094 1 h s 0 0 * v 0 + v 0 * K2E094 1 h s 0 1 * v 1 + v 0 * K2E094 1 h s 0 2 * v 2 + v 0 * K2E094 1 h s 0 3 * v 3 + v 0 * K2E094 1 h s 0 4 * v 4 + v 0 * K2E094 1 h s 0 5 * v 5 + v 1 * K2E094 1 h s 1 0 * v 0 + v 1 * K2E094 1 h s 1 1 * v 1 + v 1 * K2E094 1 h s 1 2 * v 2 + v 1 * K2E094 1 h s 1 3 * v 3 + v 1 * K2E094 1 h s 1 4 * v 4 + v 1 * K2E094 1 h s 1 5 * v 5 + v 2 * K2E094 1 h s 2 0 * v 0 + v 2 * K2E094 1 h s 2 1 * v 1 + v 2 * K2E094 1 h s 2 2 * v 2 + v 2 * K2E094 1 h s 2 3 * v 3 + v 2 * K2E094 1 h s 2 4 * v 4 + v 2 * K2E094 1 h s 2 5 * v 5 + v 3 * K2E094 1 h s 3 0 * v 0 + v 3 * K2E094 1 h s 3 1 * v 1 + v 3 * K2E094 1 h s 3 2 * v 2 + v 3 * K2E094 1 h s 3 3 * v 3 + v 3 * K2E094 1 h s 3 4 * v 4 + v 3 * K2E094 1 h s 3 5 * v 5 + v 4 * K2E094 1 h s 4 0 * v 0 + v 4 * K2E094 1 h s 4 1 * v 1 + v 4 * K2E094 1 h s 4 2 * v 2 + v 4 * K2E094 1 h s 4 3 * v 3 + v 4 * K2E094 1 h s 4 4 * v 4 + v 4 * K2E094 1 h s 4 5 * v 5 + v 5 * K2E094 1 h s 5 0 * v 0 + v 5 * K2E094 1 h s 5 1 * v 1 + v 5 * K2E094 1 h s 5 2 * v 2 + v 5 * K2E094 1 h s 5 3 * v 3 + v 5 * K2E094 1 h s 5 4 * v 4 + v 5 * K2E094 1 h s 5 5 * v 5) with hg | hg
  · exact hg
  · exfalso
    have hneg : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 1 h s 0 0 * v 0 + v 0 * K2E094 1 h s 0 1 * v 1 + v 0 * K2E094 1 h s 0 2 * v 2 + v 0 * K2E094 1 h s 0 3 * v 3 + v 0 * K2E094 1 h s 0 4 * v 4 + v 0 * K2E094 1 h s 0 5 * v 5 + v 1 * K2E094 1 h s 1 0 * v 0 + v 1 * K2E094 1 h s 1 1 * v 1 + v 1 * K2E094 1 h s 1 2 * v 2 + v 1 * K2E094 1 h s 1 3 * v 3 + v 1 * K2E094 1 h s 1 4 * v 4 + v 1 * K2E094 1 h s 1 5 * v 5 + v 2 * K2E094 1 h s 2 0 * v 0 + v 2 * K2E094 1 h s 2 1 * v 1 + v 2 * K2E094 1 h s 2 2 * v 2 + v 2 * K2E094 1 h s 2 3 * v 3 + v 2 * K2E094 1 h s 2 4 * v 4 + v 2 * K2E094 1 h s 2 5 * v 5 + v 3 * K2E094 1 h s 3 0 * v 0 + v 3 * K2E094 1 h s 3 1 * v 1 + v 3 * K2E094 1 h s 3 2 * v 2 + v 3 * K2E094 1 h s 3 3 * v 3 + v 3 * K2E094 1 h s 3 4 * v 4 + v 3 * K2E094 1 h s 3 5 * v 5 + v 4 * K2E094 1 h s 4 0 * v 0 + v 4 * K2E094 1 h s 4 1 * v 1 + v 4 * K2E094 1 h s 4 2 * v 2 + v 4 * K2E094 1 h s 4 3 * v 3 + v 4 * K2E094 1 h s 4 4 * v 4 + v 4 * K2E094 1 h s 4 5 * v 5 + v 5 * K2E094 1 h s 5 0 * v 0 + v 5 * K2E094 1 h s 5 1 * v 1 + v 5 * K2E094 1 h s 5 2 * v 2 + v 5 * K2E094 1 h s 5 3 * v 3 + v 5 * K2E094 1 h s 5 4 * v 4 + v 5 * K2E094 1 h s 5 5 * v 5) < 0 := mul_neg_of_pos_of_neg hpos hg
    rw [hsplit] at hneg
    linarith

/-- Nonnegativity of the original raw block B2 on `0 < h < 1`. -/
theorem block094_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 1 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 1 h i j * v j)
      = v 0 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 0 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 2 * v 2 + v 0 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 3 * v 3 + v 0 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 4 * v 4 + v 0 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 0 5 * v 5 + v 1 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 + v 1 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 2 * v 2 + v 1 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 3 * v 3 + v 1 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 4 * v 4 + v 1 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 1 5 * v 5 + v 2 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 0 * v 0 + v 2 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 1 * v 1 + v 2 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 2 * v 2 + v 2 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 3 * v 3 + v 2 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 4 * v 4 + v 2 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 2 5 * v 5 + v 3 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 0 * v 0 + v 3 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 1 * v 1 + v 3 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 2 * v 2 + v 3 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 3 * v 3 + v 3 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 4 * v 4 + v 3 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 3 5 * v 5 + v 4 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 0 * v 0 + v 4 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 1 * v 1 + v 4 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 2 * v 2 + v 4 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 3 * v 3 + v 4 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 4 * v 4 + v 4 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 4 5 * v 5 + v 5 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 0 * v 0 + v 5 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 1 * v 1 + v 5 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 2 * v 2 + v 5 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 3 * v 3 + v 5 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 4 * v 4 + v 5 * K2E094 1 h (Real.sqrt (1 - h ^ 2)) 5 5 * v 5 := by
    simp only [Fin.sum_univ_six, Kb094_1_0_0, Kb094_1_0_1, Kb094_1_0_2, Kb094_1_0_3, Kb094_1_0_4, Kb094_1_0_5, Kb094_1_1_0, Kb094_1_1_1, Kb094_1_1_2, Kb094_1_1_3, Kb094_1_1_4, Kb094_1_1_5, Kb094_1_2_0, Kb094_1_2_1, Kb094_1_2_2, Kb094_1_2_3, Kb094_1_2_4, Kb094_1_2_5, Kb094_1_3_0, Kb094_1_3_1, Kb094_1_3_2, Kb094_1_3_3, Kb094_1_3_4, Kb094_1_3_5, Kb094_1_4_0, Kb094_1_4_1, Kb094_1_4_2, Kb094_1_4_3, Kb094_1_4_4, Kb094_1_4_5, Kb094_1_5_0, Kb094_1_5_1, Kb094_1_5_2, Kb094_1_5_3, Kb094_1_5_4, Kb094_1_5_5]
    ring1
  rw [hexp]
  exact blockgen094_1 h (Real.sqrt (1 - h ^ 2)) h0 h1 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem clr094_2_0_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_2_0_0]
  try field_simp
  all_goals ring1

theorem clr094_2_0_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 0 1 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_2_0_1]
  try field_simp
  all_goals ring1

theorem clr094_2_0_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 0 2 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_2_0_2]
  try field_simp
  all_goals ring1

theorem clr094_2_0_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 0 3 = (0:ℝ) := by
  rw [Ke094_2_0_3]
  try field_simp
  all_goals ring1

theorem clr094_2_0_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 0 4 = (0:ℝ) := by
  rw [Ke094_2_0_4]
  try field_simp
  all_goals ring1

theorem clr094_2_0_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 0 5 = (0:ℝ) := by
  rw [Ke094_2_0_5]
  try field_simp
  all_goals ring1

theorem clr094_2_1_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 1 0 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_2_1_0]
  try field_simp
  all_goals ring1

theorem clr094_2_1_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 1 1 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) := by
  rw [Ke094_2_1_1]
  try field_simp
  all_goals ring1

theorem clr094_2_1_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 1 2 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_2_1_2]
  try field_simp
  all_goals ring1

theorem clr094_2_1_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 1 3 = (0:ℝ) := by
  rw [Ke094_2_1_3]
  try field_simp
  all_goals ring1

theorem clr094_2_1_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 1 4 = ((8:ℝ)*h^2*s^2) := by
  rw [Ke094_2_1_4]
  try field_simp
  all_goals ring1

theorem clr094_2_1_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 1 5 = (0:ℝ) := by
  rw [Ke094_2_1_5]
  try field_simp
  all_goals ring1

theorem clr094_2_2_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 2 0 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_2_2_0]
  try field_simp
  all_goals ring1

theorem clr094_2_2_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 2 1 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_2_2_1]
  try field_simp
  all_goals ring1

theorem clr094_2_2_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 2 2 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) := by
  rw [Ke094_2_2_2]
  try field_simp
  all_goals ring1

theorem clr094_2_2_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 2 3 = (0:ℝ) := by
  rw [Ke094_2_2_3]
  try field_simp
  all_goals ring1

theorem clr094_2_2_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 2 4 = (0:ℝ) := by
  rw [Ke094_2_2_4]
  try field_simp
  all_goals ring1

theorem clr094_2_2_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 2 5 = ((-8:ℝ)*h^4) := by
  rw [Ke094_2_2_5]
  try field_simp
  all_goals ring1

theorem clr094_2_3_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 3 0 = (0:ℝ) := by
  rw [Ke094_2_3_0]
  try field_simp
  all_goals ring1

theorem clr094_2_3_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 3 1 = (0:ℝ) := by
  rw [Ke094_2_3_1]
  try field_simp
  all_goals ring1

theorem clr094_2_3_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 3 2 = (0:ℝ) := by
  rw [Ke094_2_3_2]
  try field_simp
  all_goals ring1

theorem clr094_2_3_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_2_3_3]
  try field_simp
  all_goals ring1

theorem clr094_2_3_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 3 4 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_2_3_4]
  try field_simp
  all_goals ring1

theorem clr094_2_3_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 3 5 = ((-4:ℝ)*s^3 + (-4:ℝ)*h^2*s^3) := by
  rw [Ke094_2_3_5]
  try field_simp
  all_goals ring1

theorem clr094_2_4_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 4 0 = (0:ℝ) := by
  rw [Ke094_2_4_0]
  try field_simp
  all_goals ring1

theorem clr094_2_4_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 4 1 = ((8:ℝ)*h^2*s^2) := by
  rw [Ke094_2_4_1]
  try field_simp
  all_goals ring1

theorem clr094_2_4_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 4 2 = (0:ℝ) := by
  rw [Ke094_2_4_2]
  try field_simp
  all_goals ring1

theorem clr094_2_4_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 4 3 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_2_4_3]
  try field_simp
  all_goals ring1

theorem clr094_2_4_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 4 4 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) := by
  rw [Ke094_2_4_4]
  try field_simp
  all_goals ring1

theorem clr094_2_4_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 4 5 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_2_4_5]
  try field_simp
  all_goals ring1

theorem clr094_2_5_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 5 0 = (0:ℝ) := by
  rw [Ke094_2_5_0]
  try field_simp
  all_goals ring1

theorem clr094_2_5_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 5 1 = (0:ℝ) := by
  rw [Ke094_2_5_1]
  try field_simp
  all_goals ring1

theorem clr094_2_5_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 5 2 = ((-8:ℝ)*h^4) := by
  rw [Ke094_2_5_2]
  try field_simp
  all_goals ring1

theorem clr094_2_5_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 5 3 = ((-4:ℝ)*s^3 + (-4:ℝ)*h^2*s^3) := by
  rw [Ke094_2_5_3]
  try field_simp
  all_goals ring1

theorem clr094_2_5_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 5 4 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_2_5_4]
  try field_simp
  all_goals ring1

theorem clr094_2_5_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 2 h s 5 5 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) := by
  rw [Ke094_2_5_5]
  try field_simp
  all_goals ring1

/-- Split identity for block B3: `4 h^2 s^2 * v^T K v` is the sum of the two
cleared three dimensional forms.  Proved by exact linear combination with `s^2 = 1 - h^2`. -/
theorem split094_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (hs2 : s^2 = 1 - h^2)
    (v : Fin 6 → ℝ) :
    4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 2 h s 0 0 * v 0 + v 0 * K2E094 2 h s 0 1 * v 1 + v 0 * K2E094 2 h s 0 2 * v 2 + v 0 * K2E094 2 h s 0 3 * v 3 + v 0 * K2E094 2 h s 0 4 * v 4 + v 0 * K2E094 2 h s 0 5 * v 5 + v 1 * K2E094 2 h s 1 0 * v 0 + v 1 * K2E094 2 h s 1 1 * v 1 + v 1 * K2E094 2 h s 1 2 * v 2 + v 1 * K2E094 2 h s 1 3 * v 3 + v 1 * K2E094 2 h s 1 4 * v 4 + v 1 * K2E094 2 h s 1 5 * v 5 + v 2 * K2E094 2 h s 2 0 * v 0 + v 2 * K2E094 2 h s 2 1 * v 1 + v 2 * K2E094 2 h s 2 2 * v 2 + v 2 * K2E094 2 h s 2 3 * v 3 + v 2 * K2E094 2 h s 2 4 * v 4 + v 2 * K2E094 2 h s 2 5 * v 5 + v 3 * K2E094 2 h s 3 0 * v 0 + v 3 * K2E094 2 h s 3 1 * v 1 + v 3 * K2E094 2 h s 3 2 * v 2 + v 3 * K2E094 2 h s 3 3 * v 3 + v 3 * K2E094 2 h s 3 4 * v 4 + v 3 * K2E094 2 h s 3 5 * v 5 + v 4 * K2E094 2 h s 4 0 * v 0 + v 4 * K2E094 2 h s 4 1 * v 1 + v 4 * K2E094 2 h s 4 2 * v 2 + v 4 * K2E094 2 h s 4 3 * v 3 + v 4 * K2E094 2 h s 4 4 * v 4 + v 4 * K2E094 2 h s 4 5 * v 5 + v 5 * K2E094 2 h s 5 0 * v 0 + v 5 * K2E094 2 h s 5 1 * v 1 + v 5 * K2E094 2 h s 5 2 * v 2 + v 5 * K2E094 2 h s 5 3 * v 3 + v 5 * K2E094 2 h s 5 4 * v 4 + v 5 * K2E094 2 h s 5 5 * v 5) = (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 - v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 - v 5)*h)^2 + 2*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 1 - v 4)*s)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 - v 4)*s)*((v 2 - v 5)*h)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 + v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 + v 5)*h)^2 + 2*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 1 + v 4)*s)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 + v 4)*s)*((v 2 + v 5)*h)))) := by
  have e0 : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 2 h s 0 0 * v 0 + v 0 * K2E094 2 h s 0 1 * v 1 + v 0 * K2E094 2 h s 0 2 * v 2 + v 0 * K2E094 2 h s 0 3 * v 3 + v 0 * K2E094 2 h s 0 4 * v 4 + v 0 * K2E094 2 h s 0 5 * v 5 + v 1 * K2E094 2 h s 1 0 * v 0 + v 1 * K2E094 2 h s 1 1 * v 1 + v 1 * K2E094 2 h s 1 2 * v 2 + v 1 * K2E094 2 h s 1 3 * v 3 + v 1 * K2E094 2 h s 1 4 * v 4 + v 1 * K2E094 2 h s 1 5 * v 5 + v 2 * K2E094 2 h s 2 0 * v 0 + v 2 * K2E094 2 h s 2 1 * v 1 + v 2 * K2E094 2 h s 2 2 * v 2 + v 2 * K2E094 2 h s 2 3 * v 3 + v 2 * K2E094 2 h s 2 4 * v 4 + v 2 * K2E094 2 h s 2 5 * v 5 + v 3 * K2E094 2 h s 3 0 * v 0 + v 3 * K2E094 2 h s 3 1 * v 1 + v 3 * K2E094 2 h s 3 2 * v 2 + v 3 * K2E094 2 h s 3 3 * v 3 + v 3 * K2E094 2 h s 3 4 * v 4 + v 3 * K2E094 2 h s 3 5 * v 5 + v 4 * K2E094 2 h s 4 0 * v 0 + v 4 * K2E094 2 h s 4 1 * v 1 + v 4 * K2E094 2 h s 4 2 * v 2 + v 4 * K2E094 2 h s 4 3 * v 3 + v 4 * K2E094 2 h s 4 4 * v 4 + v 4 * K2E094 2 h s 4 5 * v 5 + v 5 * K2E094 2 h s 5 0 * v 0 + v 5 * K2E094 2 h s 5 1 * v 1 + v 5 * K2E094 2 h s 5 2 * v 2 + v 5 * K2E094 2 h s 5 3 * v 3 + v 5 * K2E094 2 h s 5 4 * v 4 + v 5 * K2E094 2 h s 5 5 * v 5) = 4*(h^2*s^2)*(v 0 * (h^2*s^2 * K2E094 2 h s 0 0) * v 0 + v 0 * (h^2*s^2 * K2E094 2 h s 0 1) * v 1 + v 0 * (h^2*s^2 * K2E094 2 h s 0 2) * v 2 + v 0 * (h^2*s^2 * K2E094 2 h s 0 3) * v 3 + v 0 * (h^2*s^2 * K2E094 2 h s 0 4) * v 4 + v 0 * (h^2*s^2 * K2E094 2 h s 0 5) * v 5 + v 1 * (h^2*s^2 * K2E094 2 h s 1 0) * v 0 + v 1 * (h^2*s^2 * K2E094 2 h s 1 1) * v 1 + v 1 * (h^2*s^2 * K2E094 2 h s 1 2) * v 2 + v 1 * (h^2*s^2 * K2E094 2 h s 1 3) * v 3 + v 1 * (h^2*s^2 * K2E094 2 h s 1 4) * v 4 + v 1 * (h^2*s^2 * K2E094 2 h s 1 5) * v 5 + v 2 * (h^2*s^2 * K2E094 2 h s 2 0) * v 0 + v 2 * (h^2*s^2 * K2E094 2 h s 2 1) * v 1 + v 2 * (h^2*s^2 * K2E094 2 h s 2 2) * v 2 + v 2 * (h^2*s^2 * K2E094 2 h s 2 3) * v 3 + v 2 * (h^2*s^2 * K2E094 2 h s 2 4) * v 4 + v 2 * (h^2*s^2 * K2E094 2 h s 2 5) * v 5 + v 3 * (h^2*s^2 * K2E094 2 h s 3 0) * v 0 + v 3 * (h^2*s^2 * K2E094 2 h s 3 1) * v 1 + v 3 * (h^2*s^2 * K2E094 2 h s 3 2) * v 2 + v 3 * (h^2*s^2 * K2E094 2 h s 3 3) * v 3 + v 3 * (h^2*s^2 * K2E094 2 h s 3 4) * v 4 + v 3 * (h^2*s^2 * K2E094 2 h s 3 5) * v 5 + v 4 * (h^2*s^2 * K2E094 2 h s 4 0) * v 0 + v 4 * (h^2*s^2 * K2E094 2 h s 4 1) * v 1 + v 4 * (h^2*s^2 * K2E094 2 h s 4 2) * v 2 + v 4 * (h^2*s^2 * K2E094 2 h s 4 3) * v 3 + v 4 * (h^2*s^2 * K2E094 2 h s 4 4) * v 4 + v 4 * (h^2*s^2 * K2E094 2 h s 4 5) * v 5 + v 5 * (h^2*s^2 * K2E094 2 h s 5 0) * v 0 + v 5 * (h^2*s^2 * K2E094 2 h s 5 1) * v 1 + v 5 * (h^2*s^2 * K2E094 2 h s 5 2) * v 2 + v 5 * (h^2*s^2 * K2E094 2 h s 5 3) * v 3 + v 5 * (h^2*s^2 * K2E094 2 h s 5 4) * v 4 + v 5 * (h^2*s^2 * K2E094 2 h s 5 5) * v 5) := by ring
  rw [e0, clr094_2_0_0 h s hh hs, clr094_2_0_1 h s hh hs, clr094_2_0_2 h s hh hs, clr094_2_0_3 h s hh hs, clr094_2_0_4 h s hh hs, clr094_2_0_5 h s hh hs, clr094_2_1_0 h s hh hs, clr094_2_1_1 h s hh hs, clr094_2_1_2 h s hh hs, clr094_2_1_3 h s hh hs, clr094_2_1_4 h s hh hs, clr094_2_1_5 h s hh hs, clr094_2_2_0 h s hh hs, clr094_2_2_1 h s hh hs, clr094_2_2_2 h s hh hs, clr094_2_2_3 h s hh hs, clr094_2_2_4 h s hh hs, clr094_2_2_5 h s hh hs, clr094_2_3_0 h s hh hs, clr094_2_3_1 h s hh hs, clr094_2_3_2 h s hh hs, clr094_2_3_3 h s hh hs, clr094_2_3_4 h s hh hs, clr094_2_3_5 h s hh hs, clr094_2_4_0 h s hh hs, clr094_2_4_1 h s hh hs, clr094_2_4_2 h s hh hs, clr094_2_4_3 h s hh hs, clr094_2_4_4 h s hh hs, clr094_2_4_5 h s hh hs, clr094_2_5_0 h s hh hs, clr094_2_5_1 h s hh hs, clr094_2_5_2 h s hh hs, clr094_2_5_3 h s hh hs, clr094_2_5_4 h s hh hs, clr094_2_5_5 h s hh hs]
  linear_combination (v 0 * v 1 * ((-32:ℝ)*h^5*s^2) + v 0 * v 2 * ((32:ℝ)*h^2*s + (32:ℝ)*h^2*s^3 + (32:ℝ)*h^4*s^3 + (-32:ℝ)*h^6*s) + v 1 * v 2 * ((64:ℝ)*h^5*s + (-64:ℝ)*h^7*s) + v 1 * v 4 * ((64:ℝ)*h^4*s^2) + v 2 * v 2 * ((32:ℝ)*h^2 + (8:ℝ)*h^4 + (32:ℝ)*h^6 + (-32:ℝ)*h^8) + v 2 * v 5 * ((-64:ℝ)*h^6) + v 3 * v 4 * ((32:ℝ)*h^5*s^2) + v 3 * v 5 * ((-32:ℝ)*h^2*s + (-32:ℝ)*h^2*s^3 + (-32:ℝ)*h^4*s^3 + (32:ℝ)*h^6*s) + v 4 * v 5 * ((64:ℝ)*h^5*s + (-64:ℝ)*h^7*s) + v 5 * v 5 * ((32:ℝ)*h^2 + (8:ℝ)*h^4 + (32:ℝ)*h^6 + (-32:ℝ)*h^8)) * hs2

/-- Nonnegativity of block B3 in the free variables (h, s). -/
theorem blockgen094_2 (h s : ℝ) (h0 : 0 < h) (h1 : h < 1) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 6 → ℝ) :
    0 ≤ v 0 * K2E094 2 h s 0 0 * v 0 + v 0 * K2E094 2 h s 0 1 * v 1 + v 0 * K2E094 2 h s 0 2 * v 2 + v 0 * K2E094 2 h s 0 3 * v 3 + v 0 * K2E094 2 h s 0 4 * v 4 + v 0 * K2E094 2 h s 0 5 * v 5 + v 1 * K2E094 2 h s 1 0 * v 0 + v 1 * K2E094 2 h s 1 1 * v 1 + v 1 * K2E094 2 h s 1 2 * v 2 + v 1 * K2E094 2 h s 1 3 * v 3 + v 1 * K2E094 2 h s 1 4 * v 4 + v 1 * K2E094 2 h s 1 5 * v 5 + v 2 * K2E094 2 h s 2 0 * v 0 + v 2 * K2E094 2 h s 2 1 * v 1 + v 2 * K2E094 2 h s 2 2 * v 2 + v 2 * K2E094 2 h s 2 3 * v 3 + v 2 * K2E094 2 h s 2 4 * v 4 + v 2 * K2E094 2 h s 2 5 * v 5 + v 3 * K2E094 2 h s 3 0 * v 0 + v 3 * K2E094 2 h s 3 1 * v 1 + v 3 * K2E094 2 h s 3 2 * v 2 + v 3 * K2E094 2 h s 3 3 * v 3 + v 3 * K2E094 2 h s 3 4 * v 4 + v 3 * K2E094 2 h s 3 5 * v 5 + v 4 * K2E094 2 h s 4 0 * v 0 + v 4 * K2E094 2 h s 4 1 * v 1 + v 4 * K2E094 2 h s 4 2 * v 2 + v 4 * K2E094 2 h s 4 3 * v 3 + v 4 * K2E094 2 h s 4 4 * v 4 + v 4 * K2E094 2 h s 4 5 * v 5 + v 5 * K2E094 2 h s 5 0 * v 0 + v 5 * K2E094 2 h s 5 1 * v 1 + v 5 * K2E094 2 h s 5 2 * v 2 + v 5 * K2E094 2 h s 5 3 * v 3 + v 5 * K2E094 2 h s 5 4 * v 4 + v 5 * K2E094 2 h s 5 5 * v 5 := by
  have hx0 : (0:ℝ) < h^2 := pow_pos h0 2
  have hx1 : h^2 < 1 := by nlinarith
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have h1p : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B3_p_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)^2 := by
    have hq := minor_B3_p_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)^2 = ((32:ℝ)*(h ^ 2) + (64:ℝ)*(h ^ 2)^2 + (-32:ℝ)*(h ^ 2)^3 + (-64:ℝ)*(h ^ 2)^4 + (192:ℝ)*(h ^ 2)^5 + (-64:ℝ)*(h ^ 2)^6) := by ring
    rw [ee]; exact hq
  have h3p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)) := by
    have hq := minor_B3_p_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)) = ((1152:ℝ)*(h ^ 2)^2 + (2176:ℝ)*(h ^ 2)^3 + (-8064:ℝ)*(h ^ 2)^4 + (11136:ℝ)*(h ^ 2)^5 + (-8192:ℝ)*(h ^ 2)^6 + (2048:ℝ)*(h ^ 2)^7 + (-256:ℝ)*(h ^ 2)^8) := by ring
    rw [ee]; exact hq
  have h1m : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B3_m_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)^2 := by
    have hq := minor_B3_m_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)^2 = ((32:ℝ)*(h ^ 2) + (192:ℝ)*(h ^ 2)^2 + (-32:ℝ)*(h ^ 2)^3 + (-192:ℝ)*(h ^ 2)^4 + (192:ℝ)*(h ^ 2)^5 + (-64:ℝ)*(h ^ 2)^6) := by ring
    rw [ee]; exact hq
  have h3m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)) := by
    have hq := minor_B3_m_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)) = ((1152:ℝ)*(h ^ 2)^2 + (5760:ℝ)*(h ^ 2)^3 + (-13696:ℝ)*(h ^ 2)^4 + (3456:ℝ)*(h ^ 2)^5 + (5632:ℝ)*(h ^ 2)^6 + (-2048:ℝ)*(h ^ 2)^7 + (-256:ℝ)*(h ^ 2)^8) := by ring
    rw [ee]; exact hq
  have hrhs : 0 ≤ (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 - v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 - v 5)*h)^2 + 2*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 1 - v 4)*s)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 - v 4)*s)*((v 2 - v 5)*h)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 + v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 + v 5)*h)^2 + 2*(((-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 1 + v 4)*s)) + ((8:ℝ) + (-8:ℝ)*h^2 + (-8:ℝ)*h^4 + (8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 + v 4)*s)*((v 2 + v 5)*h)))) :=
    add_nonneg (psd3_of_minors _ _ _ _ _ _ _ _ _ h1p h2p h3p)
      (psd3_of_minors _ _ _ _ _ _ _ _ _ h1m h2m h3m)
  have hsplit := split094_2 h s hh hs hs2 v
  have hpos : (0:ℝ) < 4*(h^2*s^2)*(h^2*s^2) :=
    mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))
  rcases le_or_lt 0 (v 0 * K2E094 2 h s 0 0 * v 0 + v 0 * K2E094 2 h s 0 1 * v 1 + v 0 * K2E094 2 h s 0 2 * v 2 + v 0 * K2E094 2 h s 0 3 * v 3 + v 0 * K2E094 2 h s 0 4 * v 4 + v 0 * K2E094 2 h s 0 5 * v 5 + v 1 * K2E094 2 h s 1 0 * v 0 + v 1 * K2E094 2 h s 1 1 * v 1 + v 1 * K2E094 2 h s 1 2 * v 2 + v 1 * K2E094 2 h s 1 3 * v 3 + v 1 * K2E094 2 h s 1 4 * v 4 + v 1 * K2E094 2 h s 1 5 * v 5 + v 2 * K2E094 2 h s 2 0 * v 0 + v 2 * K2E094 2 h s 2 1 * v 1 + v 2 * K2E094 2 h s 2 2 * v 2 + v 2 * K2E094 2 h s 2 3 * v 3 + v 2 * K2E094 2 h s 2 4 * v 4 + v 2 * K2E094 2 h s 2 5 * v 5 + v 3 * K2E094 2 h s 3 0 * v 0 + v 3 * K2E094 2 h s 3 1 * v 1 + v 3 * K2E094 2 h s 3 2 * v 2 + v 3 * K2E094 2 h s 3 3 * v 3 + v 3 * K2E094 2 h s 3 4 * v 4 + v 3 * K2E094 2 h s 3 5 * v 5 + v 4 * K2E094 2 h s 4 0 * v 0 + v 4 * K2E094 2 h s 4 1 * v 1 + v 4 * K2E094 2 h s 4 2 * v 2 + v 4 * K2E094 2 h s 4 3 * v 3 + v 4 * K2E094 2 h s 4 4 * v 4 + v 4 * K2E094 2 h s 4 5 * v 5 + v 5 * K2E094 2 h s 5 0 * v 0 + v 5 * K2E094 2 h s 5 1 * v 1 + v 5 * K2E094 2 h s 5 2 * v 2 + v 5 * K2E094 2 h s 5 3 * v 3 + v 5 * K2E094 2 h s 5 4 * v 4 + v 5 * K2E094 2 h s 5 5 * v 5) with hg | hg
  · exact hg
  · exfalso
    have hneg : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 2 h s 0 0 * v 0 + v 0 * K2E094 2 h s 0 1 * v 1 + v 0 * K2E094 2 h s 0 2 * v 2 + v 0 * K2E094 2 h s 0 3 * v 3 + v 0 * K2E094 2 h s 0 4 * v 4 + v 0 * K2E094 2 h s 0 5 * v 5 + v 1 * K2E094 2 h s 1 0 * v 0 + v 1 * K2E094 2 h s 1 1 * v 1 + v 1 * K2E094 2 h s 1 2 * v 2 + v 1 * K2E094 2 h s 1 3 * v 3 + v 1 * K2E094 2 h s 1 4 * v 4 + v 1 * K2E094 2 h s 1 5 * v 5 + v 2 * K2E094 2 h s 2 0 * v 0 + v 2 * K2E094 2 h s 2 1 * v 1 + v 2 * K2E094 2 h s 2 2 * v 2 + v 2 * K2E094 2 h s 2 3 * v 3 + v 2 * K2E094 2 h s 2 4 * v 4 + v 2 * K2E094 2 h s 2 5 * v 5 + v 3 * K2E094 2 h s 3 0 * v 0 + v 3 * K2E094 2 h s 3 1 * v 1 + v 3 * K2E094 2 h s 3 2 * v 2 + v 3 * K2E094 2 h s 3 3 * v 3 + v 3 * K2E094 2 h s 3 4 * v 4 + v 3 * K2E094 2 h s 3 5 * v 5 + v 4 * K2E094 2 h s 4 0 * v 0 + v 4 * K2E094 2 h s 4 1 * v 1 + v 4 * K2E094 2 h s 4 2 * v 2 + v 4 * K2E094 2 h s 4 3 * v 3 + v 4 * K2E094 2 h s 4 4 * v 4 + v 4 * K2E094 2 h s 4 5 * v 5 + v 5 * K2E094 2 h s 5 0 * v 0 + v 5 * K2E094 2 h s 5 1 * v 1 + v 5 * K2E094 2 h s 5 2 * v 2 + v 5 * K2E094 2 h s 5 3 * v 3 + v 5 * K2E094 2 h s 5 4 * v 4 + v 5 * K2E094 2 h s 5 5 * v 5) < 0 := mul_neg_of_pos_of_neg hpos hg
    rw [hsplit] at hneg
    linarith

/-- Nonnegativity of the original raw block B3 on `0 < h < 1`. -/
theorem block094_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 2 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 2 h i j * v j)
      = v 0 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 0 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 2 * v 2 + v 0 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 3 * v 3 + v 0 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 4 * v 4 + v 0 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 0 5 * v 5 + v 1 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 + v 1 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 2 * v 2 + v 1 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 3 * v 3 + v 1 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 4 * v 4 + v 1 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 1 5 * v 5 + v 2 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 0 * v 0 + v 2 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 1 * v 1 + v 2 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 2 * v 2 + v 2 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 3 * v 3 + v 2 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 4 * v 4 + v 2 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 2 5 * v 5 + v 3 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 0 * v 0 + v 3 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 1 * v 1 + v 3 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 2 * v 2 + v 3 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 3 * v 3 + v 3 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 4 * v 4 + v 3 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 3 5 * v 5 + v 4 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 0 * v 0 + v 4 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 1 * v 1 + v 4 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 2 * v 2 + v 4 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 3 * v 3 + v 4 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 4 * v 4 + v 4 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 4 5 * v 5 + v 5 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 0 * v 0 + v 5 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 1 * v 1 + v 5 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 2 * v 2 + v 5 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 3 * v 3 + v 5 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 4 * v 4 + v 5 * K2E094 2 h (Real.sqrt (1 - h ^ 2)) 5 5 * v 5 := by
    simp only [Fin.sum_univ_six, Kb094_2_0_0, Kb094_2_0_1, Kb094_2_0_2, Kb094_2_0_3, Kb094_2_0_4, Kb094_2_0_5, Kb094_2_1_0, Kb094_2_1_1, Kb094_2_1_2, Kb094_2_1_3, Kb094_2_1_4, Kb094_2_1_5, Kb094_2_2_0, Kb094_2_2_1, Kb094_2_2_2, Kb094_2_2_3, Kb094_2_2_4, Kb094_2_2_5, Kb094_2_3_0, Kb094_2_3_1, Kb094_2_3_2, Kb094_2_3_3, Kb094_2_3_4, Kb094_2_3_5, Kb094_2_4_0, Kb094_2_4_1, Kb094_2_4_2, Kb094_2_4_3, Kb094_2_4_4, Kb094_2_4_5, Kb094_2_5_0, Kb094_2_5_1, Kb094_2_5_2, Kb094_2_5_3, Kb094_2_5_4, Kb094_2_5_5]
    ring1
  rw [hexp]
  exact blockgen094_2 h (Real.sqrt (1 - h ^ 2)) h0 h1 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem clr094_3_0_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 0 0 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_3_0_0]
  try field_simp
  all_goals ring1

theorem clr094_3_0_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 0 1 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_3_0_1]
  try field_simp
  all_goals ring1

theorem clr094_3_0_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 0 2 = ((-4:ℝ)*s^3 + (-4:ℝ)*h^2*s^3) := by
  rw [Ke094_3_0_2]
  try field_simp
  all_goals ring1

theorem clr094_3_0_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 0 3 = (0:ℝ) := by
  rw [Ke094_3_0_3]
  try field_simp
  all_goals ring1

theorem clr094_3_0_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 0 4 = (0:ℝ) := by
  rw [Ke094_3_0_4]
  try field_simp
  all_goals ring1

theorem clr094_3_0_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 0 5 = (0:ℝ) := by
  rw [Ke094_3_0_5]
  try field_simp
  all_goals ring1

theorem clr094_3_1_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 1 0 = ((4:ℝ)*h^3*s^2) := by
  rw [Ke094_3_1_0]
  try field_simp
  all_goals ring1

theorem clr094_3_1_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 1 1 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) := by
  rw [Ke094_3_1_1]
  try field_simp
  all_goals ring1

theorem clr094_3_1_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 1 2 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_3_1_2]
  try field_simp
  all_goals ring1

theorem clr094_3_1_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 1 3 = (0:ℝ) := by
  rw [Ke094_3_1_3]
  try field_simp
  all_goals ring1

theorem clr094_3_1_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 1 4 = ((-8:ℝ)*h^2*s^2) := by
  rw [Ke094_3_1_4]
  try field_simp
  all_goals ring1

theorem clr094_3_1_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 1 5 = (0:ℝ) := by
  rw [Ke094_3_1_5]
  try field_simp
  all_goals ring1

theorem clr094_3_2_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 2 0 = ((-4:ℝ)*s^3 + (-4:ℝ)*h^2*s^3) := by
  rw [Ke094_3_2_0]
  try field_simp
  all_goals ring1

theorem clr094_3_2_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 2 1 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_3_2_1]
  try field_simp
  all_goals ring1

theorem clr094_3_2_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 2 2 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) := by
  rw [Ke094_3_2_2]
  try field_simp
  all_goals ring1

theorem clr094_3_2_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 2 3 = (0:ℝ) := by
  rw [Ke094_3_2_3]
  try field_simp
  all_goals ring1

theorem clr094_3_2_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 2 4 = (0:ℝ) := by
  rw [Ke094_3_2_4]
  try field_simp
  all_goals ring1

theorem clr094_3_2_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 2 5 = ((8:ℝ)*h^4) := by
  rw [Ke094_3_2_5]
  try field_simp
  all_goals ring1

theorem clr094_3_3_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 3 0 = (0:ℝ) := by
  rw [Ke094_3_3_0]
  try field_simp
  all_goals ring1

theorem clr094_3_3_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 3 1 = (0:ℝ) := by
  rw [Ke094_3_3_1]
  try field_simp
  all_goals ring1

theorem clr094_3_3_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 3 2 = (0:ℝ) := by
  rw [Ke094_3_3_2]
  try field_simp
  all_goals ring1

theorem clr094_3_3_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 3 3 = ((2:ℝ) + (2:ℝ)*h^2) := by
  rw [Ke094_3_3_3]
  try field_simp
  all_goals ring1

theorem clr094_3_3_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 3 4 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_3_3_4]
  try field_simp
  all_goals ring1

theorem clr094_3_3_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 3 5 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_3_3_5]
  try field_simp
  all_goals ring1

theorem clr094_3_4_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 4 0 = (0:ℝ) := by
  rw [Ke094_3_4_0]
  try field_simp
  all_goals ring1

theorem clr094_3_4_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 4 1 = ((-8:ℝ)*h^2*s^2) := by
  rw [Ke094_3_4_1]
  try field_simp
  all_goals ring1

theorem clr094_3_4_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 4 2 = (0:ℝ) := by
  rw [Ke094_3_4_2]
  try field_simp
  all_goals ring1

theorem clr094_3_4_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 4 3 = ((-4:ℝ)*h^3*s^2) := by
  rw [Ke094_3_4_3]
  try field_simp
  all_goals ring1

theorem clr094_3_4_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 4 4 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) := by
  rw [Ke094_3_4_4]
  try field_simp
  all_goals ring1

theorem clr094_3_4_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 4 5 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_3_4_5]
  try field_simp
  all_goals ring1

theorem clr094_3_5_0 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 5 0 = (0:ℝ) := by
  rw [Ke094_3_5_0]
  try field_simp
  all_goals ring1

theorem clr094_3_5_1 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 5 1 = (0:ℝ) := by
  rw [Ke094_3_5_1]
  try field_simp
  all_goals ring1

theorem clr094_3_5_2 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 5 2 = ((8:ℝ)*h^4) := by
  rw [Ke094_3_5_2]
  try field_simp
  all_goals ring1

theorem clr094_3_5_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 5 3 = ((4:ℝ)*s^3 + (4:ℝ)*h^2*s^3) := by
  rw [Ke094_3_5_3]
  try field_simp
  all_goals ring1

theorem clr094_3_5_4 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 5 4 = ((8:ℝ)*h^3*s + (-8:ℝ)*h^5*s) := by
  rw [Ke094_3_5_4]
  try field_simp
  all_goals ring1

theorem clr094_3_5_5 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    h^2*s^2 * K2E094 3 h s 5 5 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) := by
  rw [Ke094_3_5_5]
  try field_simp
  all_goals ring1

/-- Split identity for block B4: `4 h^2 s^2 * v^T K v` is the sum of the two
cleared three dimensional forms.  Proved by exact linear combination with `s^2 = 1 - h^2`. -/
theorem split094_3 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (hs2 : s^2 = 1 - h^2)
    (v : Fin 6 → ℝ) :
    4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 3 h s 0 0 * v 0 + v 0 * K2E094 3 h s 0 1 * v 1 + v 0 * K2E094 3 h s 0 2 * v 2 + v 0 * K2E094 3 h s 0 3 * v 3 + v 0 * K2E094 3 h s 0 4 * v 4 + v 0 * K2E094 3 h s 0 5 * v 5 + v 1 * K2E094 3 h s 1 0 * v 0 + v 1 * K2E094 3 h s 1 1 * v 1 + v 1 * K2E094 3 h s 1 2 * v 2 + v 1 * K2E094 3 h s 1 3 * v 3 + v 1 * K2E094 3 h s 1 4 * v 4 + v 1 * K2E094 3 h s 1 5 * v 5 + v 2 * K2E094 3 h s 2 0 * v 0 + v 2 * K2E094 3 h s 2 1 * v 1 + v 2 * K2E094 3 h s 2 2 * v 2 + v 2 * K2E094 3 h s 2 3 * v 3 + v 2 * K2E094 3 h s 2 4 * v 4 + v 2 * K2E094 3 h s 2 5 * v 5 + v 3 * K2E094 3 h s 3 0 * v 0 + v 3 * K2E094 3 h s 3 1 * v 1 + v 3 * K2E094 3 h s 3 2 * v 2 + v 3 * K2E094 3 h s 3 3 * v 3 + v 3 * K2E094 3 h s 3 4 * v 4 + v 3 * K2E094 3 h s 3 5 * v 5 + v 4 * K2E094 3 h s 4 0 * v 0 + v 4 * K2E094 3 h s 4 1 * v 1 + v 4 * K2E094 3 h s 4 2 * v 2 + v 4 * K2E094 3 h s 4 3 * v 3 + v 4 * K2E094 3 h s 4 4 * v 4 + v 4 * K2E094 3 h s 4 5 * v 5 + v 5 * K2E094 3 h s 5 0 * v 0 + v 5 * K2E094 3 h s 5 1 * v 1 + v 5 * K2E094 3 h s 5 2 * v 2 + v 5 * K2E094 3 h s 5 3 * v 3 + v 5 * K2E094 3 h s 5 4 * v 4 + v 5 * K2E094 3 h s 5 5 * v 5) = (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 - v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 - v 5)*h)^2 + 2*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 1 - v 4)*s)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 - v 4)*s)*((v 2 - v 5)*h)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 + v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 + v 5)*h)^2 + 2*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 1 + v 4)*s)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 + v 4)*s)*((v 2 + v 5)*h)))) := by
  have e0 : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 3 h s 0 0 * v 0 + v 0 * K2E094 3 h s 0 1 * v 1 + v 0 * K2E094 3 h s 0 2 * v 2 + v 0 * K2E094 3 h s 0 3 * v 3 + v 0 * K2E094 3 h s 0 4 * v 4 + v 0 * K2E094 3 h s 0 5 * v 5 + v 1 * K2E094 3 h s 1 0 * v 0 + v 1 * K2E094 3 h s 1 1 * v 1 + v 1 * K2E094 3 h s 1 2 * v 2 + v 1 * K2E094 3 h s 1 3 * v 3 + v 1 * K2E094 3 h s 1 4 * v 4 + v 1 * K2E094 3 h s 1 5 * v 5 + v 2 * K2E094 3 h s 2 0 * v 0 + v 2 * K2E094 3 h s 2 1 * v 1 + v 2 * K2E094 3 h s 2 2 * v 2 + v 2 * K2E094 3 h s 2 3 * v 3 + v 2 * K2E094 3 h s 2 4 * v 4 + v 2 * K2E094 3 h s 2 5 * v 5 + v 3 * K2E094 3 h s 3 0 * v 0 + v 3 * K2E094 3 h s 3 1 * v 1 + v 3 * K2E094 3 h s 3 2 * v 2 + v 3 * K2E094 3 h s 3 3 * v 3 + v 3 * K2E094 3 h s 3 4 * v 4 + v 3 * K2E094 3 h s 3 5 * v 5 + v 4 * K2E094 3 h s 4 0 * v 0 + v 4 * K2E094 3 h s 4 1 * v 1 + v 4 * K2E094 3 h s 4 2 * v 2 + v 4 * K2E094 3 h s 4 3 * v 3 + v 4 * K2E094 3 h s 4 4 * v 4 + v 4 * K2E094 3 h s 4 5 * v 5 + v 5 * K2E094 3 h s 5 0 * v 0 + v 5 * K2E094 3 h s 5 1 * v 1 + v 5 * K2E094 3 h s 5 2 * v 2 + v 5 * K2E094 3 h s 5 3 * v 3 + v 5 * K2E094 3 h s 5 4 * v 4 + v 5 * K2E094 3 h s 5 5 * v 5) = 4*(h^2*s^2)*(v 0 * (h^2*s^2 * K2E094 3 h s 0 0) * v 0 + v 0 * (h^2*s^2 * K2E094 3 h s 0 1) * v 1 + v 0 * (h^2*s^2 * K2E094 3 h s 0 2) * v 2 + v 0 * (h^2*s^2 * K2E094 3 h s 0 3) * v 3 + v 0 * (h^2*s^2 * K2E094 3 h s 0 4) * v 4 + v 0 * (h^2*s^2 * K2E094 3 h s 0 5) * v 5 + v 1 * (h^2*s^2 * K2E094 3 h s 1 0) * v 0 + v 1 * (h^2*s^2 * K2E094 3 h s 1 1) * v 1 + v 1 * (h^2*s^2 * K2E094 3 h s 1 2) * v 2 + v 1 * (h^2*s^2 * K2E094 3 h s 1 3) * v 3 + v 1 * (h^2*s^2 * K2E094 3 h s 1 4) * v 4 + v 1 * (h^2*s^2 * K2E094 3 h s 1 5) * v 5 + v 2 * (h^2*s^2 * K2E094 3 h s 2 0) * v 0 + v 2 * (h^2*s^2 * K2E094 3 h s 2 1) * v 1 + v 2 * (h^2*s^2 * K2E094 3 h s 2 2) * v 2 + v 2 * (h^2*s^2 * K2E094 3 h s 2 3) * v 3 + v 2 * (h^2*s^2 * K2E094 3 h s 2 4) * v 4 + v 2 * (h^2*s^2 * K2E094 3 h s 2 5) * v 5 + v 3 * (h^2*s^2 * K2E094 3 h s 3 0) * v 0 + v 3 * (h^2*s^2 * K2E094 3 h s 3 1) * v 1 + v 3 * (h^2*s^2 * K2E094 3 h s 3 2) * v 2 + v 3 * (h^2*s^2 * K2E094 3 h s 3 3) * v 3 + v 3 * (h^2*s^2 * K2E094 3 h s 3 4) * v 4 + v 3 * (h^2*s^2 * K2E094 3 h s 3 5) * v 5 + v 4 * (h^2*s^2 * K2E094 3 h s 4 0) * v 0 + v 4 * (h^2*s^2 * K2E094 3 h s 4 1) * v 1 + v 4 * (h^2*s^2 * K2E094 3 h s 4 2) * v 2 + v 4 * (h^2*s^2 * K2E094 3 h s 4 3) * v 3 + v 4 * (h^2*s^2 * K2E094 3 h s 4 4) * v 4 + v 4 * (h^2*s^2 * K2E094 3 h s 4 5) * v 5 + v 5 * (h^2*s^2 * K2E094 3 h s 5 0) * v 0 + v 5 * (h^2*s^2 * K2E094 3 h s 5 1) * v 1 + v 5 * (h^2*s^2 * K2E094 3 h s 5 2) * v 2 + v 5 * (h^2*s^2 * K2E094 3 h s 5 3) * v 3 + v 5 * (h^2*s^2 * K2E094 3 h s 5 4) * v 4 + v 5 * (h^2*s^2 * K2E094 3 h s 5 5) * v 5) := by ring
  rw [e0, clr094_3_0_0 h s hh hs, clr094_3_0_1 h s hh hs, clr094_3_0_2 h s hh hs, clr094_3_0_3 h s hh hs, clr094_3_0_4 h s hh hs, clr094_3_0_5 h s hh hs, clr094_3_1_0 h s hh hs, clr094_3_1_1 h s hh hs, clr094_3_1_2 h s hh hs, clr094_3_1_3 h s hh hs, clr094_3_1_4 h s hh hs, clr094_3_1_5 h s hh hs, clr094_3_2_0 h s hh hs, clr094_3_2_1 h s hh hs, clr094_3_2_2 h s hh hs, clr094_3_2_3 h s hh hs, clr094_3_2_4 h s hh hs, clr094_3_2_5 h s hh hs, clr094_3_3_0 h s hh hs, clr094_3_3_1 h s hh hs, clr094_3_3_2 h s hh hs, clr094_3_3_3 h s hh hs, clr094_3_3_4 h s hh hs, clr094_3_3_5 h s hh hs, clr094_3_4_0 h s hh hs, clr094_3_4_1 h s hh hs, clr094_3_4_2 h s hh hs, clr094_3_4_3 h s hh hs, clr094_3_4_4 h s hh hs, clr094_3_4_5 h s hh hs, clr094_3_5_0 h s hh hs, clr094_3_5_1 h s hh hs, clr094_3_5_2 h s hh hs, clr094_3_5_3 h s hh hs, clr094_3_5_4 h s hh hs, clr094_3_5_5 h s hh hs]
  linear_combination (v 0 * v 1 * ((32:ℝ)*h^5*s^2) + v 0 * v 2 * ((-32:ℝ)*h^2*s + (-32:ℝ)*h^2*s^3 + (-32:ℝ)*h^4*s^3 + (32:ℝ)*h^6*s) + v 1 * v 2 * ((64:ℝ)*h^5*s + (-64:ℝ)*h^7*s) + v 1 * v 4 * ((-64:ℝ)*h^4*s^2) + v 2 * v 2 * ((32:ℝ)*h^2 + (8:ℝ)*h^4 + (32:ℝ)*h^6 + (-32:ℝ)*h^8) + v 2 * v 5 * ((64:ℝ)*h^6) + v 3 * v 4 * ((-32:ℝ)*h^5*s^2) + v 3 * v 5 * ((32:ℝ)*h^2*s + (32:ℝ)*h^2*s^3 + (32:ℝ)*h^4*s^3 + (-32:ℝ)*h^6*s) + v 4 * v 5 * ((64:ℝ)*h^5*s + (-64:ℝ)*h^7*s) + v 5 * v 5 * ((32:ℝ)*h^2 + (8:ℝ)*h^4 + (32:ℝ)*h^6 + (-32:ℝ)*h^8)) * hs2

/-- Nonnegativity of block B4 in the free variables (h, s). -/
theorem blockgen094_3 (h s : ℝ) (h0 : 0 < h) (h1 : h < 1) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 6 → ℝ) :
    0 ≤ v 0 * K2E094 3 h s 0 0 * v 0 + v 0 * K2E094 3 h s 0 1 * v 1 + v 0 * K2E094 3 h s 0 2 * v 2 + v 0 * K2E094 3 h s 0 3 * v 3 + v 0 * K2E094 3 h s 0 4 * v 4 + v 0 * K2E094 3 h s 0 5 * v 5 + v 1 * K2E094 3 h s 1 0 * v 0 + v 1 * K2E094 3 h s 1 1 * v 1 + v 1 * K2E094 3 h s 1 2 * v 2 + v 1 * K2E094 3 h s 1 3 * v 3 + v 1 * K2E094 3 h s 1 4 * v 4 + v 1 * K2E094 3 h s 1 5 * v 5 + v 2 * K2E094 3 h s 2 0 * v 0 + v 2 * K2E094 3 h s 2 1 * v 1 + v 2 * K2E094 3 h s 2 2 * v 2 + v 2 * K2E094 3 h s 2 3 * v 3 + v 2 * K2E094 3 h s 2 4 * v 4 + v 2 * K2E094 3 h s 2 5 * v 5 + v 3 * K2E094 3 h s 3 0 * v 0 + v 3 * K2E094 3 h s 3 1 * v 1 + v 3 * K2E094 3 h s 3 2 * v 2 + v 3 * K2E094 3 h s 3 3 * v 3 + v 3 * K2E094 3 h s 3 4 * v 4 + v 3 * K2E094 3 h s 3 5 * v 5 + v 4 * K2E094 3 h s 4 0 * v 0 + v 4 * K2E094 3 h s 4 1 * v 1 + v 4 * K2E094 3 h s 4 2 * v 2 + v 4 * K2E094 3 h s 4 3 * v 3 + v 4 * K2E094 3 h s 4 4 * v 4 + v 4 * K2E094 3 h s 4 5 * v 5 + v 5 * K2E094 3 h s 5 0 * v 0 + v 5 * K2E094 3 h s 5 1 * v 1 + v 5 * K2E094 3 h s 5 2 * v 2 + v 5 * K2E094 3 h s 5 3 * v 3 + v 5 * K2E094 3 h s 5 4 * v 4 + v 5 * K2E094 3 h s 5 5 * v 5 := by
  have hx0 : (0:ℝ) < h^2 := pow_pos h0 2
  have hx1 : h^2 < 1 := by nlinarith
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have h1p : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B4_p_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)^2 := by
    have hq := minor_B4_p_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)^2 = ((32:ℝ)*(h ^ 2) + (192:ℝ)*(h ^ 2)^2 + (-32:ℝ)*(h ^ 2)^3 + (-192:ℝ)*(h ^ 2)^4 + (192:ℝ)*(h ^ 2)^5 + (-64:ℝ)*(h ^ 2)^6) := by ring
    rw [ee]; exact hq
  have h3p : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)) := by
    have hq := minor_B4_p_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)) = ((1152:ℝ)*(h ^ 2)^2 + (5760:ℝ)*(h ^ 2)^3 + (-13696:ℝ)*(h ^ 2)^4 + (3456:ℝ)*(h ^ 2)^5 + (5632:ℝ)*(h ^ 2)^6 + (-2048:ℝ)*(h ^ 2)^7 + (-256:ℝ)*(h ^ 2)^8) := by ring
    rw [ee]; exact hq
  have h1m : 0 < ((4:ℝ) + (4:ℝ)*h^2) := by
    have hq := minor_B4_m_1 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2) = ((4:ℝ) + (4:ℝ)*(h ^ 2)) := by ring
    rw [ee]; exact hq
  have h2m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)^2 := by
    have hq := minor_B4_m_2 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)^2 = ((32:ℝ)*(h ^ 2) + (64:ℝ)*(h ^ 2)^2 + (-32:ℝ)*(h ^ 2)^3 + (-64:ℝ)*(h ^ 2)^4 + (192:ℝ)*(h ^ 2)^5 + (-64:ℝ)*(h ^ 2)^6) := by ring
    rw [ee]; exact hq
  have h3m : 0 < ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)) := by
    have hq := minor_B4_m_3 (h^2) hx0 hx1
    have ee : ((4:ℝ) + (4:ℝ)*h^2)*(((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)^2) - ((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8) - ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)) = ((1152:ℝ)*(h ^ 2)^2 + (2176:ℝ)*(h ^ 2)^3 + (-8064:ℝ)*(h ^ 2)^4 + (11136:ℝ)*(h ^ 2)^5 + (-8192:ℝ)*(h ^ 2)^6 + (2048:ℝ)*(h ^ 2)^7 + (-256:ℝ)*(h ^ 2)^8) := by ring
    rw [ee]; exact hq
  have hrhs : 0 ≤ (((4:ℝ) + (4:ℝ)*h^2)*((v 0 + v 3)*h*s)^2 + ((8:ℝ)*h^2 + (40:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 - v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (-4:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 - v 5)*h)^2 + 2*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 1 - v 4)*s)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 + v 3)*h*s)*((v 2 - v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 - v 4)*s)*((v 2 - v 5)*h)))) + (((4:ℝ) + (4:ℝ)*h^2)*((v 0 - v 3)*h*s)^2 + ((8:ℝ)*h^2 + (8:ℝ)*h^4 + (-16:ℝ)*h^6 + (16:ℝ)*h^8)*((v 1 + v 4)*s)^2 + ((16:ℝ) + (-12:ℝ)*h^2 + (28:ℝ)*h^4 + (-48:ℝ)*h^6 + (16:ℝ)*h^8)*((v 2 + v 5)*h)^2 + 2*(((8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 1 + v 4)*s)) + ((-8:ℝ) + (8:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6)*(((v 0 - v 3)*h*s)*((v 2 + v 5)*h)) + ((16:ℝ)*h^4 + (-32:ℝ)*h^6 + (16:ℝ)*h^8)*(((v 1 + v 4)*s)*((v 2 + v 5)*h)))) :=
    add_nonneg (psd3_of_minors _ _ _ _ _ _ _ _ _ h1p h2p h3p)
      (psd3_of_minors _ _ _ _ _ _ _ _ _ h1m h2m h3m)
  have hsplit := split094_3 h s hh hs hs2 v
  have hpos : (0:ℝ) < 4*(h^2*s^2)*(h^2*s^2) :=
    mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))) (mul_pos (pow_pos h0 2) (pow_pos hs0 2))
  rcases le_or_lt 0 (v 0 * K2E094 3 h s 0 0 * v 0 + v 0 * K2E094 3 h s 0 1 * v 1 + v 0 * K2E094 3 h s 0 2 * v 2 + v 0 * K2E094 3 h s 0 3 * v 3 + v 0 * K2E094 3 h s 0 4 * v 4 + v 0 * K2E094 3 h s 0 5 * v 5 + v 1 * K2E094 3 h s 1 0 * v 0 + v 1 * K2E094 3 h s 1 1 * v 1 + v 1 * K2E094 3 h s 1 2 * v 2 + v 1 * K2E094 3 h s 1 3 * v 3 + v 1 * K2E094 3 h s 1 4 * v 4 + v 1 * K2E094 3 h s 1 5 * v 5 + v 2 * K2E094 3 h s 2 0 * v 0 + v 2 * K2E094 3 h s 2 1 * v 1 + v 2 * K2E094 3 h s 2 2 * v 2 + v 2 * K2E094 3 h s 2 3 * v 3 + v 2 * K2E094 3 h s 2 4 * v 4 + v 2 * K2E094 3 h s 2 5 * v 5 + v 3 * K2E094 3 h s 3 0 * v 0 + v 3 * K2E094 3 h s 3 1 * v 1 + v 3 * K2E094 3 h s 3 2 * v 2 + v 3 * K2E094 3 h s 3 3 * v 3 + v 3 * K2E094 3 h s 3 4 * v 4 + v 3 * K2E094 3 h s 3 5 * v 5 + v 4 * K2E094 3 h s 4 0 * v 0 + v 4 * K2E094 3 h s 4 1 * v 1 + v 4 * K2E094 3 h s 4 2 * v 2 + v 4 * K2E094 3 h s 4 3 * v 3 + v 4 * K2E094 3 h s 4 4 * v 4 + v 4 * K2E094 3 h s 4 5 * v 5 + v 5 * K2E094 3 h s 5 0 * v 0 + v 5 * K2E094 3 h s 5 1 * v 1 + v 5 * K2E094 3 h s 5 2 * v 2 + v 5 * K2E094 3 h s 5 3 * v 3 + v 5 * K2E094 3 h s 5 4 * v 4 + v 5 * K2E094 3 h s 5 5 * v 5) with hg | hg
  · exact hg
  · exfalso
    have hneg : 4*(h^2*s^2)*(h^2*s^2) * (v 0 * K2E094 3 h s 0 0 * v 0 + v 0 * K2E094 3 h s 0 1 * v 1 + v 0 * K2E094 3 h s 0 2 * v 2 + v 0 * K2E094 3 h s 0 3 * v 3 + v 0 * K2E094 3 h s 0 4 * v 4 + v 0 * K2E094 3 h s 0 5 * v 5 + v 1 * K2E094 3 h s 1 0 * v 0 + v 1 * K2E094 3 h s 1 1 * v 1 + v 1 * K2E094 3 h s 1 2 * v 2 + v 1 * K2E094 3 h s 1 3 * v 3 + v 1 * K2E094 3 h s 1 4 * v 4 + v 1 * K2E094 3 h s 1 5 * v 5 + v 2 * K2E094 3 h s 2 0 * v 0 + v 2 * K2E094 3 h s 2 1 * v 1 + v 2 * K2E094 3 h s 2 2 * v 2 + v 2 * K2E094 3 h s 2 3 * v 3 + v 2 * K2E094 3 h s 2 4 * v 4 + v 2 * K2E094 3 h s 2 5 * v 5 + v 3 * K2E094 3 h s 3 0 * v 0 + v 3 * K2E094 3 h s 3 1 * v 1 + v 3 * K2E094 3 h s 3 2 * v 2 + v 3 * K2E094 3 h s 3 3 * v 3 + v 3 * K2E094 3 h s 3 4 * v 4 + v 3 * K2E094 3 h s 3 5 * v 5 + v 4 * K2E094 3 h s 4 0 * v 0 + v 4 * K2E094 3 h s 4 1 * v 1 + v 4 * K2E094 3 h s 4 2 * v 2 + v 4 * K2E094 3 h s 4 3 * v 3 + v 4 * K2E094 3 h s 4 4 * v 4 + v 4 * K2E094 3 h s 4 5 * v 5 + v 5 * K2E094 3 h s 5 0 * v 0 + v 5 * K2E094 3 h s 5 1 * v 1 + v 5 * K2E094 3 h s 5 2 * v 2 + v 5 * K2E094 3 h s 5 3 * v 3 + v 5 * K2E094 3 h s 5 4 * v 4 + v 5 * K2E094 3 h s 5 5 * v 5) < 0 := mul_neg_of_pos_of_neg hpos hg
    rw [hsplit] at hneg
    linarith

/-- Nonnegativity of the original raw block B4 on `0 < h < 1`. -/
theorem block094_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 3 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 3 h i j * v j)
      = v 0 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 0 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 2 * v 2 + v 0 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 3 * v 3 + v 0 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 4 * v 4 + v 0 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 0 5 * v 5 + v 1 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 + v 1 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 2 * v 2 + v 1 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 3 * v 3 + v 1 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 4 * v 4 + v 1 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 1 5 * v 5 + v 2 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 0 * v 0 + v 2 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 1 * v 1 + v 2 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 2 * v 2 + v 2 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 3 * v 3 + v 2 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 4 * v 4 + v 2 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 2 5 * v 5 + v 3 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 0 * v 0 + v 3 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 1 * v 1 + v 3 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 2 * v 2 + v 3 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 3 * v 3 + v 3 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 4 * v 4 + v 3 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 3 5 * v 5 + v 4 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 0 * v 0 + v 4 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 1 * v 1 + v 4 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 2 * v 2 + v 4 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 3 * v 3 + v 4 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 4 * v 4 + v 4 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 4 5 * v 5 + v 5 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 0 * v 0 + v 5 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 1 * v 1 + v 5 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 2 * v 2 + v 5 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 3 * v 3 + v 5 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 4 * v 4 + v 5 * K2E094 3 h (Real.sqrt (1 - h ^ 2)) 5 5 * v 5 := by
    simp only [Fin.sum_univ_six, Kb094_3_0_0, Kb094_3_0_1, Kb094_3_0_2, Kb094_3_0_3, Kb094_3_0_4, Kb094_3_0_5, Kb094_3_1_0, Kb094_3_1_1, Kb094_3_1_2, Kb094_3_1_3, Kb094_3_1_4, Kb094_3_1_5, Kb094_3_2_0, Kb094_3_2_1, Kb094_3_2_2, Kb094_3_2_3, Kb094_3_2_4, Kb094_3_2_5, Kb094_3_3_0, Kb094_3_3_1, Kb094_3_3_2, Kb094_3_3_3, Kb094_3_3_4, Kb094_3_3_5, Kb094_3_4_0, Kb094_3_4_1, Kb094_3_4_2, Kb094_3_4_3, Kb094_3_4_4, Kb094_3_4_5, Kb094_3_5_0, Kb094_3_5_1, Kb094_3_5_2, Kb094_3_5_3, Kb094_3_5_4, Kb094_3_5_5]
    ring1
  rw [hexp]
  exact blockgen094_3 h (Real.sqrt (1 - h ^ 2)) h0 h1 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

/-- P094 consumer: all four original ordered raw blocks are nonnegative. -/
theorem hardK2_psd094 (b : Fin 4) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 b h i j * v j := by
  fin_cases b
  · exact block094_0 h h0 h1 v
  · exact block094_1 h h0 h1 v
  · exact block094_2 h h0 h1 v
  · exact block094_3 h h0 h1 v

end KWHardK2094
