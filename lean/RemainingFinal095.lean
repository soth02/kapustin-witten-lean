import FiniteTwo095
import RemainingData095
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packet 095 : nonnegativity of the ten remaining ORIGINAL raw mode-2 blocks

Route (frozen plan): the positive clearing `A = h^2 s^2 * D K D` with
`D = diag (h^a_i s^b_i) > 0` turns each raw Laurent block into a polynomial
matrix; the pair blocks have equal cleared diagonals and split as
`2 q_A = (a+b)(z0+z1)^2 + (a-b)(z0-z1)^2`; the quartet blocks are `[[U,V],[V,U]]`
and split as `2 q_A(w) = q_(U+V)(w0+w2,w1+w3) + q_(U-V)(w0-w2,w1-w3)`, with
`w = (h*s*v0, v1, h*s*v2, v3)` so that `D w = h*s*v` and no inverse is needed.
Every scalar sign is a scaled-Bernstein identity
`p = sum_i beta_i h^(2i) s^(2(n-i))` with `beta_i >= 0`, valid because
`s^2 = 1 - h^2` on the open height interval.  Only `0 < h < 1` is assumed.
-/

set_option autoImplicit false

namespace KWRemaining095

open Finset


theorem bernP095_0_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (2:ℝ) + (7:ℝ)*h^2 = (2:ℝ)*s^2 + (9:ℝ)*h^2 := by
  linear_combination ((-2:ℝ)) * hs2

theorem bernP095_0_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (2:ℝ) + (-1:ℝ)*h^2 = (2:ℝ)*s^2 + (1:ℝ)*h^2 := by
  linear_combination ((-2:ℝ)) * hs2

theorem splitP095_0 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 0 h s 0 0 * v0 + v0 * K2Epair095 0 h s 0 1 * v1 + v1 * K2Epair095 0 h s 1 0 * v0 + v1 * K2Epair095 0 h s 1 1 * v1)
      = ((2:ℝ) + (7:ℝ)*h^2) * (v0 + v1)^2 + ((2:ℝ) + (-1:ℝ)*h^2) * (v0 - v1)^2 := by
  rw [KeP095_0_0_0, KeP095_0_0_1, KeP095_0_1_0, KeP095_0_1_1]
  field_simp
  ring

theorem pairgen095_0 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 0 h s 0 0 * v 0 + v 0 * K2Epair095 0 h s 0 1 * v 1 + v 1 * K2Epair095 0 h s 1 0 * v 0 + v 1 * K2Epair095 0 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (2:ℝ) + (7:ℝ)*h^2 := by rw [bernP095_0_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (2:ℝ) + (-1:ℝ)*h^2 := by rw [bernP095_0_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_0 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((2:ℝ) + (7:ℝ)*h^2) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((2:ℝ) + (-1:ℝ)*h^2) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 0 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 0 h i j * v j) = v 0 * K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_0_0_0, KbP095_0_0_1, KbP095_0_1_0, KbP095_0_1_1]
    ring1
  rw [hexp]
  exact pairgen095_0 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernP095_1_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (2:ℝ) + (-1:ℝ)*h^2 = (2:ℝ)*s^2 + (1:ℝ)*h^2 := by
  linear_combination ((-2:ℝ)) * hs2

theorem bernP095_1_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (2:ℝ) + (7:ℝ)*h^2 = (2:ℝ)*s^2 + (9:ℝ)*h^2 := by
  linear_combination ((-2:ℝ)) * hs2

theorem splitP095_1 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 1 h s 0 0 * v0 + v0 * K2Epair095 1 h s 0 1 * v1 + v1 * K2Epair095 1 h s 1 0 * v0 + v1 * K2Epair095 1 h s 1 1 * v1)
      = ((2:ℝ) + (-1:ℝ)*h^2) * (v0 + v1)^2 + ((2:ℝ) + (7:ℝ)*h^2) * (v0 - v1)^2 := by
  rw [KeP095_1_0_0, KeP095_1_0_1, KeP095_1_1_0, KeP095_1_1_1]
  field_simp
  ring

theorem pairgen095_1 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 1 h s 0 0 * v 0 + v 0 * K2Epair095 1 h s 0 1 * v 1 + v 1 * K2Epair095 1 h s 1 0 * v 0 + v 1 * K2Epair095 1 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (2:ℝ) + (-1:ℝ)*h^2 := by rw [bernP095_1_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (2:ℝ) + (7:ℝ)*h^2 := by rw [bernP095_1_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_1 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((2:ℝ) + (-1:ℝ)*h^2) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((2:ℝ) + (7:ℝ)*h^2) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 1 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 1 h i j * v j) = v 0 * K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_1_0_0, KbP095_1_0_1, KbP095_1_1_0, KbP095_1_1_1]
    ring1
  rw [hexp]
  exact pairgen095_1 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernP095_2_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4 = (4:ℝ)*s^4 + (18:ℝ)*h^2*s^2 + (2:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-14:ℝ)*h^2) * hs2

theorem bernP095_2_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4 = (4:ℝ)*s^4 + (18:ℝ)*h^2*s^2 + (18:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-14:ℝ)*h^2) * hs2

theorem splitP095_2 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 2 h s 0 0 * v0 + v0 * K2Epair095 2 h s 0 1 * v1 + v1 * K2Epair095 2 h s 1 0 * v0 + v1 * K2Epair095 2 h s 1 1 * v1)
      = ((4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4) * (v0 + v1)^2 + ((4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4) * (v0 - v1)^2 := by
  rw [KeP095_2_0_0, KeP095_2_0_1, KeP095_2_1_0, KeP095_2_1_1]
  field_simp
  ring

theorem pairgen095_2 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 2 h s 0 0 * v 0 + v 0 * K2Epair095 2 h s 0 1 * v 1 + v 1 * K2Epair095 2 h s 1 0 * v 0 + v 1 * K2Epair095 2 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4 := by rw [bernP095_2_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4 := by rw [bernP095_2_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_2 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 2 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 2 h i j * v j) = v 0 * K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_2_0_0, KbP095_2_0_1, KbP095_2_1_0, KbP095_2_1_1]
    ring1
  rw [hexp]
  exact pairgen095_2 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernP095_3_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4 = (4:ℝ)*s^4 + (42:ℝ)*h^2*s^2 + (18:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-38:ℝ)*h^2) * hs2

theorem bernP095_3_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4 = (4:ℝ)*s^4 + (10:ℝ)*h^2*s^2 + (2:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-6:ℝ)*h^2) * hs2

theorem splitP095_3 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 3 h s 0 0 * v0 + v0 * K2Epair095 3 h s 0 1 * v1 + v1 * K2Epair095 3 h s 1 0 * v0 + v1 * K2Epair095 3 h s 1 1 * v1)
      = ((4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4) * (v0 + v1)^2 + ((4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4) * (v0 - v1)^2 := by
  rw [KeP095_3_0_0, KeP095_3_0_1, KeP095_3_1_0, KeP095_3_1_1]
  field_simp
  ring

theorem pairgen095_3 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 3 h s 0 0 * v 0 + v 0 * K2Epair095 3 h s 0 1 * v 1 + v 1 * K2Epair095 3 h s 1 0 * v 0 + v 1 * K2Epair095 3 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4 := by rw [bernP095_3_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4 := by rw [bernP095_3_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_3 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 3 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 3 h i j * v j) = v 0 * K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_3_0_0, KbP095_3_0_1, KbP095_3_1_0, KbP095_3_1_1]
    ring1
  rw [hexp]
  exact pairgen095_3 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernP095_4_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4 = (4:ℝ)*s^4 + (10:ℝ)*h^2*s^2 + (2:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-6:ℝ)*h^2) * hs2

theorem bernP095_4_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4 = (4:ℝ)*s^4 + (42:ℝ)*h^2*s^2 + (18:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-38:ℝ)*h^2) * hs2

theorem splitP095_4 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 4 h s 0 0 * v0 + v0 * K2Epair095 4 h s 0 1 * v1 + v1 * K2Epair095 4 h s 1 0 * v0 + v1 * K2Epair095 4 h s 1 1 * v1)
      = ((4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4) * (v0 + v1)^2 + ((4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4) * (v0 - v1)^2 := by
  rw [KeP095_4_0_0, KeP095_4_0_1, KeP095_4_1_0, KeP095_4_1_1]
  field_simp
  ring

theorem pairgen095_4 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 4 h s 0 0 * v 0 + v 0 * K2Epair095 4 h s 0 1 * v 1 + v 1 * K2Epair095 4 h s 1 0 * v 0 + v 1 * K2Epair095 4 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4 := by rw [bernP095_4_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4 := by rw [bernP095_4_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_4 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((4:ℝ) + (2:ℝ)*h^2 + (-4:ℝ)*h^4) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((4:ℝ) + (34:ℝ)*h^2 + (-20:ℝ)*h^4) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 4 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 4 h i j * v j) = v 0 * K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_4_0_0, KbP095_4_0_1, KbP095_4_1_0, KbP095_4_1_1]
    ring1
  rw [hexp]
  exact pairgen095_4 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernP095_5_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4 = (4:ℝ)*s^4 + (18:ℝ)*h^2*s^2 + (18:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-14:ℝ)*h^2) * hs2

theorem bernP095_5_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4 = (4:ℝ)*s^4 + (18:ℝ)*h^2*s^2 + (2:ℝ)*h^4 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-14:ℝ)*h^2) * hs2

theorem splitP095_5 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 5 h s 0 0 * v0 + v0 * K2Epair095 5 h s 0 1 * v1 + v1 * K2Epair095 5 h s 1 0 * v0 + v1 * K2Epair095 5 h s 1 1 * v1)
      = ((4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4) * (v0 + v1)^2 + ((4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4) * (v0 - v1)^2 := by
  rw [KeP095_5_0_0, KeP095_5_0_1, KeP095_5_1_0, KeP095_5_1_1]
  field_simp
  ring

theorem pairgen095_5 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 5 h s 0 0 * v 0 + v 0 * K2Epair095 5 h s 0 1 * v 1 + v 1 * K2Epair095 5 h s 1 0 * v 0 + v 1 * K2Epair095 5 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4 := by rw [bernP095_5_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4 := by rw [bernP095_5_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_5 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((4:ℝ) + (10:ℝ)*h^2 + (4:ℝ)*h^4) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((4:ℝ) + (10:ℝ)*h^2 + (-12:ℝ)*h^4) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 5 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 5 h i j * v j) = v 0 * K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_5_0_0, KbP095_5_0_1, KbP095_5_1_0, KbP095_5_1_1]
    ring1
  rw [hexp]
  exact pairgen095_5 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernP095_6_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 = (12:ℝ)*h^2*s^2 + (8:ℝ)*h^4 := by
  linear_combination ((-20:ℝ)*h^2) * hs2

theorem bernP095_6_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 = (28:ℝ)*h^2*s^2 + (8:ℝ)*h^4 := by
  linear_combination ((-20:ℝ)*h^2) * hs2

theorem splitP095_6 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 6 h s 0 0 * v0 + v0 * K2Epair095 6 h s 0 1 * v1 + v1 * K2Epair095 6 h s 1 0 * v0 + v1 * K2Epair095 6 h s 1 1 * v1)
      = ((20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v0 + v1)^2 + ((20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v0 - v1)^2 := by
  rw [KeP095_6_0_0, KeP095_6_0_1, KeP095_6_1_0, KeP095_6_1_1]
  field_simp
  ring

theorem pairgen095_6 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 6 h s 0 0 * v 0 + v 0 * K2Epair095 6 h s 0 1 * v 1 + v 1 * K2Epair095 6 h s 1 0 * v 0 + v 1 * K2Epair095 6 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 := by rw [bernP095_6_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 := by rw [bernP095_6_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_6 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 6 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 6 h i j * v j) = v 0 * K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_6_0_0, KbP095_6_0_1, KbP095_6_1_0, KbP095_6_1_1]
    ring1
  rw [hexp]
  exact pairgen095_6 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernP095_7_p (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 = (28:ℝ)*h^2*s^2 + (8:ℝ)*h^4 := by
  linear_combination ((-20:ℝ)*h^2) * hs2

theorem bernP095_7_m (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 = (12:ℝ)*h^2*s^2 + (8:ℝ)*h^4 := by
  linear_combination ((-20:ℝ)*h^2) * hs2

theorem splitP095_7 (h s v0 v1 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2) * (v0 * K2Epair095 7 h s 0 0 * v0 + v0 * K2Epair095 7 h s 0 1 * v1 + v1 * K2Epair095 7 h s 1 0 * v0 + v1 * K2Epair095 7 h s 1 1 * v1)
      = ((20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v0 + v1)^2 + ((20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v0 - v1)^2 := by
  rw [KeP095_7_0_0, KeP095_7_0_1, KeP095_7_1_0, KeP095_7_1_1]
  field_simp
  ring

theorem pairgen095_7 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 2 → ℝ) :
    0 ≤ v 0 * K2Epair095 7 h s 0 0 * v 0 + v 0 * K2Epair095 7 h s 0 1 * v 1 + v 1 * K2Epair095 7 h s 1 0 * v 0 + v 1 * K2Epair095 7 h s 1 1 * v 1 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hp : (0:ℝ) ≤ (20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 := by rw [bernP095_7_p h s hs2]; positivity
  have hm : (0:ℝ) ≤ (20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4 := by rw [bernP095_7_m h s hs2]; positivity
  have ht : (0:ℝ) < 2*(h^2*s^2) := by
    have : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    linarith
  refine of_scaled095 _ _ ht ?_
  rw [splitP095_7 h s (v 0) (v 1) hh hs]
  have e1 : (0:ℝ) ≤ ((20:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v 0 + v 1)^2 := mul_nonneg hp (sq_nonneg _)
  have e2 : (0:ℝ) ≤ ((20:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-12:ℝ)*h^4) * (v 0 - v 1)^2 := mul_nonneg hm (sq_nonneg _)
  linarith

theorem pair095_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 7 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 7 h i j * v j) = v 0 * K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 1 * K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 := by
    simp only [Fin.sum_univ_two, KbP095_7_0_0, KbP095_7_0_1, KbP095_7_1_0, KbP095_7_1_1]
    ring1
  rw [hexp]
  exact pairgen095_7 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

/-- P095 consumer (eight ordered original raw two-slot blocks). -/
theorem remaining2_psd095 (b : Fin 8) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (v : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * K2pair095 b h i j * v j := by
  fin_cases b
  · exact pair095_0 h h0 h1 v
  · exact pair095_1 h h0 h1 v
  · exact pair095_2 h h0 h1 v
  · exact pair095_3 h h0 h1 v
  · exact pair095_4 h h0 h1 v
  · exact pair095_5 h h0 h1 v
  · exact pair095_6 h h0 h1 v
  · exact pair095_7 h h0 h1 v

theorem bernQ095_0_p_d (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 = (4:ℝ)*s^6 + (32:ℝ)*h^2*s^4 + (44:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-4:ℝ)*s^4 + (-16:ℝ)*h^2 + (-28:ℝ)*h^2*s^2 + (-16:ℝ)*h^4) * hs2

theorem bernQ095_0_p_det (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (168:ℝ)*h^4*s^2 + (376:ℝ)*h^6*s^2 + (336:ℝ)*h^6*s^4 + (-352:ℝ)*h^8*s^2 + (-320:ℝ)*h^8*s^4 + (-240:ℝ)*h^10*s^2 + (192:ℝ)*h^10*s^4 + (256:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 = (168:ℝ)*h^4*s^8 + (1216:ℝ)*h^6*s^6 + (920:ℝ)*h^8*s^4 + (144:ℝ)*h^10*s^2 := by
  linear_combination ((-168:ℝ)*h^4*s^2 + (-168:ℝ)*h^4*s^4 + (-168:ℝ)*h^4*s^6 + (-544:ℝ)*h^6*s^2 + (-1048:ℝ)*h^6*s^4 + (-192:ℝ)*h^8*s^2 + (192:ℝ)*h^10*s^2 + (-64:ℝ)*h^12*s^2) * hs2

theorem bernQ095_0_m_d (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 = (4:ℝ)*s^6 + (16:ℝ)*h^2*s^4 + (28:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-4:ℝ)*s^4 + (-16:ℝ)*h^2 + (-12:ℝ)*h^2*s^2 + (-16:ℝ)*h^4) * hs2

theorem bernQ095_0_m_det (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (40:ℝ)*h^4*s^2 + (56:ℝ)*h^6*s^2 + (-80:ℝ)*h^6*s^4 + (-160:ℝ)*h^8*s^2 + (64:ℝ)*h^8*s^4 + (16:ℝ)*h^10*s^2 + (64:ℝ)*h^10*s^4 + (128:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 = (40:ℝ)*h^4*s^8 + (96:ℝ)*h^6*s^6 + (56:ℝ)*h^8*s^4 + (16:ℝ)*h^10*s^2 := by
  linear_combination ((-40:ℝ)*h^4*s^2 + (-40:ℝ)*h^4*s^4 + (-40:ℝ)*h^4*s^6 + (-96:ℝ)*h^6*s^2 + (-56:ℝ)*h^6*s^4 + (64:ℝ)*h^8*s^2 + (64:ℝ)*h^10*s^2 + (-64:ℝ)*h^12*s^2) * hs2

theorem splitQ095_0 (h s v0 v1 v2 v3 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2)*(h^2*s^2) * (v0 * K2Equart095 0 h s 0 0 * v0 + v0 * K2Equart095 0 h s 0 1 * v1 + v0 * K2Equart095 0 h s 0 2 * v2 + v0 * K2Equart095 0 h s 0 3 * v3 + v1 * K2Equart095 0 h s 1 0 * v0 + v1 * K2Equart095 0 h s 1 1 * v1 + v1 * K2Equart095 0 h s 1 2 * v2 + v1 * K2Equart095 0 h s 1 3 * v3 + v2 * K2Equart095 0 h s 2 0 * v0 + v2 * K2Equart095 0 h s 2 1 * v1 + v2 * K2Equart095 0 h s 2 2 * v2 + v2 * K2Equart095 0 h s 2 3 * v3 + v3 * K2Equart095 0 h s 3 0 * v0 + v3 * K2Equart095 0 h s 3 1 * v1 + v3 * K2Equart095 0 h s 3 2 * v2 + v3 * K2Equart095 0 h s 3 3 * v3)
      = (((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((h*s*v0) + (h*s*v2))^2
          + 2*(((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) * (((h*s*v0) + (h*s*v2)) * (v1 + v3))) + ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) * (v1 + v3)^2)
        + (((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((h*s*v0) - (h*s*v2))^2
          + 2*(((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) * (((h*s*v0) - (h*s*v2)) * (v1 - v3))) + ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) * (v1 - v3)^2) := by
  rw [KeQ095_0_0_0, KeQ095_0_0_1, KeQ095_0_0_2, KeQ095_0_0_3, KeQ095_0_1_0, KeQ095_0_1_1, KeQ095_0_1_2, KeQ095_0_1_3, KeQ095_0_2_0, KeQ095_0_2_1, KeQ095_0_2_2, KeQ095_0_2_3, KeQ095_0_3_0, KeQ095_0_3_1, KeQ095_0_3_2, KeQ095_0_3_3]
  field_simp
  ring

theorem quartgen095_0 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 4 → ℝ) :
    0 ≤ v 0 * K2Equart095 0 h s 0 0 * v 0 + v 0 * K2Equart095 0 h s 0 1 * v 1 + v 0 * K2Equart095 0 h s 0 2 * v 2 + v 0 * K2Equart095 0 h s 0 3 * v 3 + v 1 * K2Equart095 0 h s 1 0 * v 0 + v 1 * K2Equart095 0 h s 1 1 * v 1 + v 1 * K2Equart095 0 h s 1 2 * v 2 + v 1 * K2Equart095 0 h s 1 3 * v 3 + v 2 * K2Equart095 0 h s 2 0 * v 0 + v 2 * K2Equart095 0 h s 2 1 * v 1 + v 2 * K2Equart095 0 h s 2 2 * v 2 + v 2 * K2Equart095 0 h s 2 3 * v 3 + v 3 * K2Equart095 0 h s 3 0 * v 0 + v 3 * K2Equart095 0 h s 3 1 * v 1 + v 3 * K2Equart095 0 h s 3 2 * v 2 + v 3 * K2Equart095 0 h s 3 3 * v 3 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hdp : (0:ℝ) < (4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 := by
    rw [bernQ095_0_p_d h s hs2]
    have hh1 : (0:ℝ) < s^6 := pow_pos hs0 6
    have hh2 : (0:ℝ) ≤ (32:ℝ)*h^2*s^4 + (44:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by positivity
    linarith
  have hDp : (0:ℝ) ≤ ((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 := by
    have hz : ((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 = (168:ℝ)*h^4*s^2 + (376:ℝ)*h^6*s^2 + (336:ℝ)*h^6*s^4 + (-352:ℝ)*h^8*s^2 + (-320:ℝ)*h^8*s^4 + (-240:ℝ)*h^10*s^2 + (192:ℝ)*h^10*s^4 + (256:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 := by ring
    rw [hz, bernQ095_0_p_det h s hs2]
    positivity
  have hdm : (0:ℝ) < (4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 := by
    rw [bernQ095_0_m_d h s hs2]
    have hh1 : (0:ℝ) < s^6 := pow_pos hs0 6
    have hh2 : (0:ℝ) ≤ (16:ℝ)*h^2*s^4 + (28:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by positivity
    linarith
  have hDm : (0:ℝ) ≤ ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 := by
    have hz : ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 = (40:ℝ)*h^4*s^2 + (56:ℝ)*h^6*s^2 + (-80:ℝ)*h^6*s^4 + (-160:ℝ)*h^8*s^2 + (64:ℝ)*h^8*s^4 + (16:ℝ)*h^10*s^2 + (64:ℝ)*h^10*s^4 + (128:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 := by ring
    rw [hz, bernQ095_0_m_det h s hs2]
    positivity
  have ht : (0:ℝ) < 2*(h^2*s^2)*(h^2*s^2) := by
    have hq : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    nlinarith [hq]
  refine of_scaled095 _ _ ht ?_
  rw [splitQ095_0 h s (v 0) (v 1) (v 2) (v 3) hh hs]
  have e1 := two_nonneg095 ((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) ((h*s*(v 0)) + (h*s*(v 2))) ((v 1) + (v 3)) hdp hDp
  have e2 := two_nonneg095 ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) ((h*s*(v 0)) - (h*s*(v 2))) ((v 1) - (v 3)) hdm hDm
  linarith

theorem quartet095_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 4 → ℝ) :
    0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * K2quartet095 0 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 4, ∑ j : Fin 4, v i * K2quartet095 0 h i j * v j) = v 0 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 0 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 2 * v 2 + v 0 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 3 * v 3 + v 1 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 + v 1 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 2 * v 2 + v 1 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 3 * v 3 + v 2 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 0 * v 0 + v 2 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 1 * v 1 + v 2 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 2 * v 2 + v 2 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 3 * v 3 + v 3 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 0 * v 0 + v 3 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 1 * v 1 + v 3 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 2 * v 2 + v 3 * K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 3 * v 3 := by
    simp only [Fin.sum_univ_four, KbQ095_0_0_0, KbQ095_0_0_1, KbQ095_0_0_2, KbQ095_0_0_3, KbQ095_0_1_0, KbQ095_0_1_1, KbQ095_0_1_2, KbQ095_0_1_3, KbQ095_0_2_0, KbQ095_0_2_1, KbQ095_0_2_2, KbQ095_0_2_3, KbQ095_0_3_0, KbQ095_0_3_1, KbQ095_0_3_2, KbQ095_0_3_3]
    ring1
  rw [hexp]
  exact quartgen095_0 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

theorem bernQ095_1_p_d (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 = (4:ℝ)*s^6 + (16:ℝ)*h^2*s^4 + (28:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-4:ℝ)*s^4 + (-16:ℝ)*h^2 + (-12:ℝ)*h^2*s^2 + (-16:ℝ)*h^4) * hs2

theorem bernQ095_1_p_det (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (40:ℝ)*h^4*s^2 + (56:ℝ)*h^6*s^2 + (-80:ℝ)*h^6*s^4 + (-160:ℝ)*h^8*s^2 + (64:ℝ)*h^8*s^4 + (16:ℝ)*h^10*s^2 + (64:ℝ)*h^10*s^4 + (128:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 = (40:ℝ)*h^4*s^8 + (96:ℝ)*h^6*s^6 + (56:ℝ)*h^8*s^4 + (16:ℝ)*h^10*s^2 := by
  linear_combination ((-40:ℝ)*h^4*s^2 + (-40:ℝ)*h^4*s^4 + (-40:ℝ)*h^4*s^6 + (-96:ℝ)*h^6*s^2 + (-56:ℝ)*h^6*s^4 + (64:ℝ)*h^8*s^2 + (64:ℝ)*h^10*s^2 + (-64:ℝ)*h^12*s^2) * hs2

theorem bernQ095_1_m_d (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 = (4:ℝ)*s^6 + (32:ℝ)*h^2*s^4 + (44:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by
  linear_combination ((-4:ℝ) + (-4:ℝ)*s^2 + (-4:ℝ)*s^4 + (-16:ℝ)*h^2 + (-28:ℝ)*h^2*s^2 + (-16:ℝ)*h^4) * hs2

theorem bernQ095_1_m_det (h s : ℝ) (hs2 : s^2 = 1 - h^2) :
    (168:ℝ)*h^4*s^2 + (376:ℝ)*h^6*s^2 + (336:ℝ)*h^6*s^4 + (-352:ℝ)*h^8*s^2 + (-320:ℝ)*h^8*s^4 + (-240:ℝ)*h^10*s^2 + (192:ℝ)*h^10*s^4 + (256:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 = (168:ℝ)*h^4*s^8 + (1216:ℝ)*h^6*s^6 + (920:ℝ)*h^8*s^4 + (144:ℝ)*h^10*s^2 := by
  linear_combination ((-168:ℝ)*h^4*s^2 + (-168:ℝ)*h^4*s^4 + (-168:ℝ)*h^4*s^6 + (-544:ℝ)*h^6*s^2 + (-1048:ℝ)*h^6*s^4 + (-192:ℝ)*h^8*s^2 + (192:ℝ)*h^10*s^2 + (-64:ℝ)*h^12*s^2) * hs2

theorem splitQ095_1 (h s v0 v1 v2 v3 : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) :
    2*(h^2*s^2)*(h^2*s^2) * (v0 * K2Equart095 1 h s 0 0 * v0 + v0 * K2Equart095 1 h s 0 1 * v1 + v0 * K2Equart095 1 h s 0 2 * v2 + v0 * K2Equart095 1 h s 0 3 * v3 + v1 * K2Equart095 1 h s 1 0 * v0 + v1 * K2Equart095 1 h s 1 1 * v1 + v1 * K2Equart095 1 h s 1 2 * v2 + v1 * K2Equart095 1 h s 1 3 * v3 + v2 * K2Equart095 1 h s 2 0 * v0 + v2 * K2Equart095 1 h s 2 1 * v1 + v2 * K2Equart095 1 h s 2 2 * v2 + v2 * K2Equart095 1 h s 2 3 * v3 + v3 * K2Equart095 1 h s 3 0 * v0 + v3 * K2Equart095 1 h s 3 1 * v1 + v3 * K2Equart095 1 h s 3 2 * v2 + v3 * K2Equart095 1 h s 3 3 * v3)
      = (((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((h*s*v0) + (h*s*v2))^2
          + 2*(((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) * (((h*s*v0) + (h*s*v2)) * (v1 + v3))) + ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) * (v1 + v3)^2)
        + (((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((h*s*v0) - (h*s*v2))^2
          + 2*(((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) * (((h*s*v0) - (h*s*v2)) * (v1 - v3))) + ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) * (v1 - v3)^2) := by
  rw [KeQ095_1_0_0, KeQ095_1_0_1, KeQ095_1_0_2, KeQ095_1_0_3, KeQ095_1_1_0, KeQ095_1_1_1, KeQ095_1_1_2, KeQ095_1_1_3, KeQ095_1_2_0, KeQ095_1_2_1, KeQ095_1_2_2, KeQ095_1_2_3, KeQ095_1_3_0, KeQ095_1_3_1, KeQ095_1_3_2, KeQ095_1_3_3]
  field_simp
  ring

theorem quartgen095_1 (h s : ℝ) (h0 : 0 < h) (hs0 : 0 < s)
    (hs2 : s^2 = 1 - h^2) (v : Fin 4 → ℝ) :
    0 ≤ v 0 * K2Equart095 1 h s 0 0 * v 0 + v 0 * K2Equart095 1 h s 0 1 * v 1 + v 0 * K2Equart095 1 h s 0 2 * v 2 + v 0 * K2Equart095 1 h s 0 3 * v 3 + v 1 * K2Equart095 1 h s 1 0 * v 0 + v 1 * K2Equart095 1 h s 1 1 * v 1 + v 1 * K2Equart095 1 h s 1 2 * v 2 + v 1 * K2Equart095 1 h s 1 3 * v 3 + v 2 * K2Equart095 1 h s 2 0 * v 0 + v 2 * K2Equart095 1 h s 2 1 * v 1 + v 2 * K2Equart095 1 h s 2 2 * v 2 + v 2 * K2Equart095 1 h s 2 3 * v 3 + v 3 * K2Equart095 1 h s 3 0 * v 0 + v 3 * K2Equart095 1 h s 3 1 * v 1 + v 3 * K2Equart095 1 h s 3 2 * v 2 + v 3 * K2Equart095 1 h s 3 3 * v 3 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hs : s ≠ 0 := ne_of_gt hs0
  have hdp : (0:ℝ) < (4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 := by
    rw [bernQ095_1_p_d h s hs2]
    have hh1 : (0:ℝ) < s^6 := pow_pos hs0 6
    have hh2 : (0:ℝ) ≤ (16:ℝ)*h^2*s^4 + (28:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by positivity
    linarith
  have hDp : (0:ℝ) ≤ ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 := by
    have hz : ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 = (40:ℝ)*h^4*s^2 + (56:ℝ)*h^6*s^2 + (-80:ℝ)*h^6*s^4 + (-160:ℝ)*h^8*s^2 + (64:ℝ)*h^8*s^4 + (16:ℝ)*h^10*s^2 + (64:ℝ)*h^10*s^4 + (128:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 := by ring
    rw [hz, bernQ095_1_p_det h s hs2]
    positivity
  have hdm : (0:ℝ) < (4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6 := by
    rw [bernQ095_1_m_d h s hs2]
    have hh1 : (0:ℝ) < s^6 := pow_pos hs0 6
    have hh2 : (0:ℝ) ≤ (32:ℝ)*h^2*s^4 + (44:ℝ)*h^4*s^2 + (8:ℝ)*h^6 := by positivity
    linarith
  have hDm : (0:ℝ) ≤ ((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 := by
    have hz : ((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) * ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) - ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2)^2 = (168:ℝ)*h^4*s^2 + (376:ℝ)*h^6*s^2 + (336:ℝ)*h^6*s^4 + (-352:ℝ)*h^8*s^2 + (-320:ℝ)*h^8*s^4 + (-240:ℝ)*h^10*s^2 + (192:ℝ)*h^10*s^4 + (256:ℝ)*h^12*s^2 + (-64:ℝ)*h^12*s^4 + (-64:ℝ)*h^14*s^2 := by ring
    rw [hz, bernQ095_1_m_det h s hs2]
    positivity
  have ht : (0:ℝ) < 2*(h^2*s^2)*(h^2*s^2) := by
    have hq : (0:ℝ) < h^2*s^2 := mul_pos (pow_pos h0 2) (pow_pos hs0 2)
    nlinarith [hq]
  refine of_scaled095 _ _ ht ?_
  rw [splitQ095_1 h s (v 0) (v 1) (v 2) (v 3) hh hs]
  have e1 := two_nonneg095 ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) ((10:ℝ)*h^4*s^2 + (-16:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) ((h*s*(v 0)) + (h*s*(v 2))) ((v 1) + (v 3)) hdp hDp
  have e2 := two_nonneg095 ((4:ℝ) + (12:ℝ)*h^2 + (8:ℝ)*h^2*s^2 + (-8:ℝ)*h^6) ((-8:ℝ)*h^4*s^2 + (8:ℝ)*h^6*s^2) ((42:ℝ)*h^4*s^2 + (-32:ℝ)*h^6*s^2 + (8:ℝ)*h^8*s^2) ((h*s*(v 0)) - (h*s*(v 2))) ((v 1) - (v 3)) hdm hDm
  linarith

theorem quartet095_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (v : Fin 4 → ℝ) :
    0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * K2quartet095 1 h i j * v j := by
  have hlt : (0:ℝ) < 1 - h^2 := by nlinarith
  have hexp : (∑ i : Fin 4, ∑ j : Fin 4, v i * K2quartet095 1 h i j * v j) = v 0 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 0 * v 0 + v 0 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 1 * v 1 + v 0 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 2 * v 2 + v 0 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 3 * v 3 + v 1 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 0 * v 0 + v 1 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 1 * v 1 + v 1 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 2 * v 2 + v 1 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 3 * v 3 + v 2 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 0 * v 0 + v 2 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 1 * v 1 + v 2 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 2 * v 2 + v 2 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 3 * v 3 + v 3 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 0 * v 0 + v 3 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 1 * v 1 + v 3 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 2 * v 2 + v 3 * K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 3 * v 3 := by
    simp only [Fin.sum_univ_four, KbQ095_1_0_0, KbQ095_1_0_1, KbQ095_1_0_2, KbQ095_1_0_3, KbQ095_1_1_0, KbQ095_1_1_1, KbQ095_1_1_2, KbQ095_1_1_3, KbQ095_1_2_0, KbQ095_1_2_1, KbQ095_1_2_2, KbQ095_1_2_3, KbQ095_1_3_0, KbQ095_1_3_1, KbQ095_1_3_2, KbQ095_1_3_3]
    ring1
  rw [hexp]
  exact quartgen095_1 h (Real.sqrt (1 - h ^ 2)) h0 (Real.sqrt_pos.mpr hlt)
    (Real.sq_sqrt hlt.le) v

/-- P095 consumer (two ordered original raw four-slot blocks). -/
theorem remaining4_psd095 (b : Fin 2) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (v : Fin 4 → ℝ) :
    0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * K2quartet095 b h i j * v j := by
  fin_cases b
  · exact quartet095_0 h h0 h1 v
  · exact quartet095_1 h h0 h1 v

end KWRemaining095
