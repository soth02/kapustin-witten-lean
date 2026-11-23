import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWHardK2094

theorem minor_B1_p_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B1_p_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((16:ℝ)*x + (56:ℝ)*x^2 + (-16:ℝ)*x^3 + (-56:ℝ)*x^4) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (16:ℝ)*x^1*(1-x)^3 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (16:ℝ)) (pow_pos hx 1)) (pow_pos hy 3)
  have T1 : (0:ℝ) ≤ (104:ℝ)*x^2*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (104:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 2)
  have T2 : (0:ℝ) ≤ (144:ℝ)*x^3*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (144:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 1)
  have key : ((16:ℝ)*x + (56:ℝ)*x^2 + (-16:ℝ)*x^3 + (-56:ℝ)*x^4) = (16:ℝ)*x^1*(1-x)^3 + (104:ℝ)*x^2*(1-x)^2 + (144:ℝ)*x^3*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2]

theorem minor_B1_p_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((1536:ℝ)*x^3 + (1472:ℝ)*x^4 + (-3648:ℝ)*x^5 + (-1856:ℝ)*x^6 + (4032:ℝ)*x^7 + (-2176:ℝ)*x^8 + (640:ℝ)*x^9) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (1536:ℝ)*x^3*(1-x)^6 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (1536:ℝ)) (pow_pos hx 3)) (pow_pos hy 6)
  have T1 : (0:ℝ) ≤ (10688:ℝ)*x^4*(1-x)^5 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10688:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 5)
  have T2 : (0:ℝ) ≤ (26752:ℝ)*x^5*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (26752:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 4)
  have T3 : (0:ℝ) ≤ (28992:ℝ)*x^6*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (28992:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 3)
  have T4 : (0:ℝ) ≤ (14336:ℝ)*x^7*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14336:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 2)
  have T5 : (0:ℝ) ≤ (2304:ℝ)*x^8*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2304:ℝ)) (pow_nonneg hx.le 8)) (pow_nonneg hy.le 1)
  have key : ((1536:ℝ)*x^3 + (1472:ℝ)*x^4 + (-3648:ℝ)*x^5 + (-1856:ℝ)*x^6 + (4032:ℝ)*x^7 + (-2176:ℝ)*x^8 + (640:ℝ)*x^9) = (1536:ℝ)*x^3*(1-x)^6 + (10688:ℝ)*x^4*(1-x)^5 + (26752:ℝ)*x^5*(1-x)^4 + (28992:ℝ)*x^6*(1-x)^3 + (14336:ℝ)*x^7*(1-x)^2 + (2304:ℝ)*x^8*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B1_m_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B1_m_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((16:ℝ)*x + (-8:ℝ)*x^2 + (-16:ℝ)*x^3 + (8:ℝ)*x^4) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (16:ℝ)*x^1*(1-x)^3 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (16:ℝ)) (pow_pos hx 1)) (pow_pos hy 3)
  have T1 : (0:ℝ) ≤ (40:ℝ)*x^2*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (40:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 2)
  have T2 : (0:ℝ) ≤ (16:ℝ)*x^3*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 1)
  have key : ((16:ℝ)*x + (-8:ℝ)*x^2 + (-16:ℝ)*x^3 + (8:ℝ)*x^4) = (16:ℝ)*x^1*(1-x)^3 + (40:ℝ)*x^2*(1-x)^2 + (16:ℝ)*x^3*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2]

theorem minor_B1_m_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((704:ℝ)*x^4 + (-832:ℝ)*x^5 + (-64:ℝ)*x^6 + (-320:ℝ)*x^7 + (896:ℝ)*x^8 + (-384:ℝ)*x^9) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (704:ℝ)*x^4*(1-x)^5 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (704:ℝ)) (pow_pos hx 4)) (pow_pos hy 5)
  have T1 : (0:ℝ) ≤ (2688:ℝ)*x^5*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2688:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 4)
  have T2 : (0:ℝ) ≤ (3648:ℝ)*x^6*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3648:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 3)
  have T3 : (0:ℝ) ≤ (1536:ℝ)*x^7*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1536:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 2)
  have T4 : (0:ℝ) ≤ (256:ℝ)*x^8*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (256:ℝ)) (pow_nonneg hx.le 8)) (pow_nonneg hy.le 1)
  have key : ((704:ℝ)*x^4 + (-832:ℝ)*x^5 + (-64:ℝ)*x^6 + (-320:ℝ)*x^7 + (896:ℝ)*x^8 + (-384:ℝ)*x^9) = (704:ℝ)*x^4*(1-x)^5 + (2688:ℝ)*x^5*(1-x)^4 + (3648:ℝ)*x^6*(1-x)^3 + (1536:ℝ)*x^7*(1-x)^2 + (256:ℝ)*x^8*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4]

theorem minor_B2_p_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B2_p_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((16:ℝ)*x + (-8:ℝ)*x^2 + (-16:ℝ)*x^3 + (8:ℝ)*x^4) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (16:ℝ)*x^1*(1-x)^3 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (16:ℝ)) (pow_pos hx 1)) (pow_pos hy 3)
  have T1 : (0:ℝ) ≤ (40:ℝ)*x^2*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (40:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 2)
  have T2 : (0:ℝ) ≤ (16:ℝ)*x^3*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 1)
  have key : ((16:ℝ)*x + (-8:ℝ)*x^2 + (-16:ℝ)*x^3 + (8:ℝ)*x^4) = (16:ℝ)*x^1*(1-x)^3 + (40:ℝ)*x^2*(1-x)^2 + (16:ℝ)*x^3*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2]

theorem minor_B2_p_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((704:ℝ)*x^4 + (-832:ℝ)*x^5 + (-64:ℝ)*x^6 + (-320:ℝ)*x^7 + (896:ℝ)*x^8 + (-384:ℝ)*x^9) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (704:ℝ)*x^4*(1-x)^5 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (704:ℝ)) (pow_pos hx 4)) (pow_pos hy 5)
  have T1 : (0:ℝ) ≤ (2688:ℝ)*x^5*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2688:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 4)
  have T2 : (0:ℝ) ≤ (3648:ℝ)*x^6*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3648:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 3)
  have T3 : (0:ℝ) ≤ (1536:ℝ)*x^7*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1536:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 2)
  have T4 : (0:ℝ) ≤ (256:ℝ)*x^8*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (256:ℝ)) (pow_nonneg hx.le 8)) (pow_nonneg hy.le 1)
  have key : ((704:ℝ)*x^4 + (-832:ℝ)*x^5 + (-64:ℝ)*x^6 + (-320:ℝ)*x^7 + (896:ℝ)*x^8 + (-384:ℝ)*x^9) = (704:ℝ)*x^4*(1-x)^5 + (2688:ℝ)*x^5*(1-x)^4 + (3648:ℝ)*x^6*(1-x)^3 + (1536:ℝ)*x^7*(1-x)^2 + (256:ℝ)*x^8*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4]

theorem minor_B2_m_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B2_m_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((16:ℝ)*x + (56:ℝ)*x^2 + (-16:ℝ)*x^3 + (-56:ℝ)*x^4) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (16:ℝ)*x^1*(1-x)^3 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (16:ℝ)) (pow_pos hx 1)) (pow_pos hy 3)
  have T1 : (0:ℝ) ≤ (104:ℝ)*x^2*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (104:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 2)
  have T2 : (0:ℝ) ≤ (144:ℝ)*x^3*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (144:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 1)
  have key : ((16:ℝ)*x + (56:ℝ)*x^2 + (-16:ℝ)*x^3 + (-56:ℝ)*x^4) = (16:ℝ)*x^1*(1-x)^3 + (104:ℝ)*x^2*(1-x)^2 + (144:ℝ)*x^3*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2]

theorem minor_B2_m_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((1536:ℝ)*x^3 + (1472:ℝ)*x^4 + (-3648:ℝ)*x^5 + (-1856:ℝ)*x^6 + (4032:ℝ)*x^7 + (-2176:ℝ)*x^8 + (640:ℝ)*x^9) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (1536:ℝ)*x^3*(1-x)^6 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (1536:ℝ)) (pow_pos hx 3)) (pow_pos hy 6)
  have T1 : (0:ℝ) ≤ (10688:ℝ)*x^4*(1-x)^5 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10688:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 5)
  have T2 : (0:ℝ) ≤ (26752:ℝ)*x^5*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (26752:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 4)
  have T3 : (0:ℝ) ≤ (28992:ℝ)*x^6*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (28992:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 3)
  have T4 : (0:ℝ) ≤ (14336:ℝ)*x^7*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14336:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 2)
  have T5 : (0:ℝ) ≤ (2304:ℝ)*x^8*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2304:ℝ)) (pow_nonneg hx.le 8)) (pow_nonneg hy.le 1)
  have key : ((1536:ℝ)*x^3 + (1472:ℝ)*x^4 + (-3648:ℝ)*x^5 + (-1856:ℝ)*x^6 + (4032:ℝ)*x^7 + (-2176:ℝ)*x^8 + (640:ℝ)*x^9) = (1536:ℝ)*x^3*(1-x)^6 + (10688:ℝ)*x^4*(1-x)^5 + (26752:ℝ)*x^5*(1-x)^4 + (28992:ℝ)*x^6*(1-x)^3 + (14336:ℝ)*x^7*(1-x)^2 + (2304:ℝ)*x^8*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

end KWHardK2094
