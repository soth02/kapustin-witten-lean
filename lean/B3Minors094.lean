import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWHardK2094

theorem minor_B3_p_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B3_p_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((32:ℝ)*x + (64:ℝ)*x^2 + (-32:ℝ)*x^3 + (-64:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (32:ℝ)*x^1*(1-x)^5 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (32:ℝ)) (pow_pos hx 1)) (pow_pos hy 5)
  have T1 : (0:ℝ) ≤ (224:ℝ)*x^2*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (224:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 4)
  have T2 : (0:ℝ) ≤ (544:ℝ)*x^3*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (544:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 3)
  have T3 : (0:ℝ) ≤ (544:ℝ)*x^4*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (544:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 2)
  have T4 : (0:ℝ) ≤ (384:ℝ)*x^5*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (384:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 1)
  have T5 : (0:ℝ) ≤ (128:ℝ)*x^6*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (128:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 0)
  have key : ((32:ℝ)*x + (64:ℝ)*x^2 + (-32:ℝ)*x^3 + (-64:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) = (32:ℝ)*x^1*(1-x)^5 + (224:ℝ)*x^2*(1-x)^4 + (544:ℝ)*x^3*(1-x)^3 + (544:ℝ)*x^4*(1-x)^2 + (384:ℝ)*x^5*(1-x)^1 + (128:ℝ)*x^6*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B3_p_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((1152:ℝ)*x^2 + (2176:ℝ)*x^3 + (-8064:ℝ)*x^4 + (11136:ℝ)*x^5 + (-8192:ℝ)*x^6 + (2048:ℝ)*x^7 + (-256:ℝ)*x^8) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (1152:ℝ)*x^2*(1-x)^6 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (1152:ℝ)) (pow_pos hx 2)) (pow_pos hy 6)
  have T1 : (0:ℝ) ≤ (9088:ℝ)*x^3*(1-x)^5 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9088:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 5)
  have T2 : (0:ℝ) ≤ (20096:ℝ)*x^4*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (20096:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 4)
  have T3 : (0:ℝ) ≤ (23680:ℝ)*x^5*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (23680:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 3)
  have T4 : (0:ℝ) ≤ (15872:ℝ)*x^6*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (15872:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 2)
  have T5 : (0:ℝ) ≤ (4608:ℝ)*x^7*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4608:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 1)
  have key : ((1152:ℝ)*x^2 + (2176:ℝ)*x^3 + (-8064:ℝ)*x^4 + (11136:ℝ)*x^5 + (-8192:ℝ)*x^6 + (2048:ℝ)*x^7 + (-256:ℝ)*x^8) = (1152:ℝ)*x^2*(1-x)^6 + (9088:ℝ)*x^3*(1-x)^5 + (20096:ℝ)*x^4*(1-x)^4 + (23680:ℝ)*x^5*(1-x)^3 + (15872:ℝ)*x^6*(1-x)^2 + (4608:ℝ)*x^7*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B3_m_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B3_m_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((32:ℝ)*x + (192:ℝ)*x^2 + (-32:ℝ)*x^3 + (-192:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (32:ℝ)*x^1*(1-x)^5 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (32:ℝ)) (pow_pos hx 1)) (pow_pos hy 5)
  have T1 : (0:ℝ) ≤ (352:ℝ)*x^2*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (352:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 4)
  have T2 : (0:ℝ) ≤ (1056:ℝ)*x^3*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1056:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 3)
  have T3 : (0:ℝ) ≤ (1184:ℝ)*x^4*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1184:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 2)
  have T4 : (0:ℝ) ≤ (640:ℝ)*x^5*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (640:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 1)
  have T5 : (0:ℝ) ≤ (128:ℝ)*x^6*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (128:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 0)
  have key : ((32:ℝ)*x + (192:ℝ)*x^2 + (-32:ℝ)*x^3 + (-192:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) = (32:ℝ)*x^1*(1-x)^5 + (352:ℝ)*x^2*(1-x)^4 + (1056:ℝ)*x^3*(1-x)^3 + (1184:ℝ)*x^4*(1-x)^2 + (640:ℝ)*x^5*(1-x)^1 + (128:ℝ)*x^6*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B3_m_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((1152:ℝ)*x^2 + (5760:ℝ)*x^3 + (-13696:ℝ)*x^4 + (3456:ℝ)*x^5 + (5632:ℝ)*x^6 + (-2048:ℝ)*x^7 + (-256:ℝ)*x^8) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (1152:ℝ)*x^2*(1-x)^6 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (1152:ℝ)) (pow_pos hx 2)) (pow_pos hy 6)
  have T1 : (0:ℝ) ≤ (12672:ℝ)*x^3*(1-x)^5 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12672:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 5)
  have T2 : (0:ℝ) ≤ (32384:ℝ)*x^4*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32384:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 4)
  have T3 : (0:ℝ) ≤ (29312:ℝ)*x^5*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29312:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 3)
  have T4 : (0:ℝ) ≤ (8704:ℝ)*x^6*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8704:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 2)
  have T5 : (0:ℝ) ≤ (512:ℝ)*x^7*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (512:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 1)
  have key : ((1152:ℝ)*x^2 + (5760:ℝ)*x^3 + (-13696:ℝ)*x^4 + (3456:ℝ)*x^5 + (5632:ℝ)*x^6 + (-2048:ℝ)*x^7 + (-256:ℝ)*x^8) = (1152:ℝ)*x^2*(1-x)^6 + (12672:ℝ)*x^3*(1-x)^5 + (32384:ℝ)*x^4*(1-x)^4 + (29312:ℝ)*x^5*(1-x)^3 + (8704:ℝ)*x^6*(1-x)^2 + (512:ℝ)*x^7*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B4_p_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B4_p_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((32:ℝ)*x + (192:ℝ)*x^2 + (-32:ℝ)*x^3 + (-192:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (32:ℝ)*x^1*(1-x)^5 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (32:ℝ)) (pow_pos hx 1)) (pow_pos hy 5)
  have T1 : (0:ℝ) ≤ (352:ℝ)*x^2*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (352:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 4)
  have T2 : (0:ℝ) ≤ (1056:ℝ)*x^3*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1056:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 3)
  have T3 : (0:ℝ) ≤ (1184:ℝ)*x^4*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1184:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 2)
  have T4 : (0:ℝ) ≤ (640:ℝ)*x^5*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (640:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 1)
  have T5 : (0:ℝ) ≤ (128:ℝ)*x^6*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (128:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 0)
  have key : ((32:ℝ)*x + (192:ℝ)*x^2 + (-32:ℝ)*x^3 + (-192:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) = (32:ℝ)*x^1*(1-x)^5 + (352:ℝ)*x^2*(1-x)^4 + (1056:ℝ)*x^3*(1-x)^3 + (1184:ℝ)*x^4*(1-x)^2 + (640:ℝ)*x^5*(1-x)^1 + (128:ℝ)*x^6*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B4_p_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((1152:ℝ)*x^2 + (5760:ℝ)*x^3 + (-13696:ℝ)*x^4 + (3456:ℝ)*x^5 + (5632:ℝ)*x^6 + (-2048:ℝ)*x^7 + (-256:ℝ)*x^8) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (1152:ℝ)*x^2*(1-x)^6 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (1152:ℝ)) (pow_pos hx 2)) (pow_pos hy 6)
  have T1 : (0:ℝ) ≤ (12672:ℝ)*x^3*(1-x)^5 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12672:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 5)
  have T2 : (0:ℝ) ≤ (32384:ℝ)*x^4*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32384:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 4)
  have T3 : (0:ℝ) ≤ (29312:ℝ)*x^5*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29312:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 3)
  have T4 : (0:ℝ) ≤ (8704:ℝ)*x^6*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8704:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 2)
  have T5 : (0:ℝ) ≤ (512:ℝ)*x^7*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (512:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 1)
  have key : ((1152:ℝ)*x^2 + (5760:ℝ)*x^3 + (-13696:ℝ)*x^4 + (3456:ℝ)*x^5 + (5632:ℝ)*x^6 + (-2048:ℝ)*x^7 + (-256:ℝ)*x^8) = (1152:ℝ)*x^2*(1-x)^6 + (12672:ℝ)*x^3*(1-x)^5 + (32384:ℝ)*x^4*(1-x)^4 + (29312:ℝ)*x^5*(1-x)^3 + (8704:ℝ)*x^6*(1-x)^2 + (512:ℝ)*x^7*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B4_m_1 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((4:ℝ) + (4:ℝ)*x) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (4:ℝ)*x^0*(1-x)^1 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (4:ℝ)) (pow_pos hx 0)) (pow_pos hy 1)
  have T1 : (0:ℝ) ≤ (8:ℝ)*x^1*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)) (pow_nonneg hx.le 1)) (pow_nonneg hy.le 0)
  have key : ((4:ℝ) + (4:ℝ)*x) = (4:ℝ)*x^0*(1-x)^1 + (8:ℝ)*x^1*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1]

theorem minor_B4_m_2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((32:ℝ)*x + (64:ℝ)*x^2 + (-32:ℝ)*x^3 + (-64:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (32:ℝ)*x^1*(1-x)^5 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (32:ℝ)) (pow_pos hx 1)) (pow_pos hy 5)
  have T1 : (0:ℝ) ≤ (224:ℝ)*x^2*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (224:ℝ)) (pow_nonneg hx.le 2)) (pow_nonneg hy.le 4)
  have T2 : (0:ℝ) ≤ (544:ℝ)*x^3*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (544:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 3)
  have T3 : (0:ℝ) ≤ (544:ℝ)*x^4*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (544:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 2)
  have T4 : (0:ℝ) ≤ (384:ℝ)*x^5*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (384:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 1)
  have T5 : (0:ℝ) ≤ (128:ℝ)*x^6*(1-x)^0 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (128:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 0)
  have key : ((32:ℝ)*x + (64:ℝ)*x^2 + (-32:ℝ)*x^3 + (-64:ℝ)*x^4 + (192:ℝ)*x^5 + (-64:ℝ)*x^6) = (32:ℝ)*x^1*(1-x)^5 + (224:ℝ)*x^2*(1-x)^4 + (544:ℝ)*x^3*(1-x)^3 + (544:ℝ)*x^4*(1-x)^2 + (384:ℝ)*x^5*(1-x)^1 + (128:ℝ)*x^6*(1-x)^0 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

theorem minor_B4_m_3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < ((1152:ℝ)*x^2 + (2176:ℝ)*x^3 + (-8064:ℝ)*x^4 + (11136:ℝ)*x^5 + (-8192:ℝ)*x^6 + (2048:ℝ)*x^7 + (-256:ℝ)*x^8) := by
  have hy : (0:ℝ) < 1 - x := by linarith
  have T0 : (0:ℝ) < (1152:ℝ)*x^2*(1-x)^6 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < (1152:ℝ)) (pow_pos hx 2)) (pow_pos hy 6)
  have T1 : (0:ℝ) ≤ (9088:ℝ)*x^3*(1-x)^5 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9088:ℝ)) (pow_nonneg hx.le 3)) (pow_nonneg hy.le 5)
  have T2 : (0:ℝ) ≤ (20096:ℝ)*x^4*(1-x)^4 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (20096:ℝ)) (pow_nonneg hx.le 4)) (pow_nonneg hy.le 4)
  have T3 : (0:ℝ) ≤ (23680:ℝ)*x^5*(1-x)^3 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (23680:ℝ)) (pow_nonneg hx.le 5)) (pow_nonneg hy.le 3)
  have T4 : (0:ℝ) ≤ (15872:ℝ)*x^6*(1-x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (15872:ℝ)) (pow_nonneg hx.le 6)) (pow_nonneg hy.le 2)
  have T5 : (0:ℝ) ≤ (4608:ℝ)*x^7*(1-x)^1 :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4608:ℝ)) (pow_nonneg hx.le 7)) (pow_nonneg hy.le 1)
  have key : ((1152:ℝ)*x^2 + (2176:ℝ)*x^3 + (-8064:ℝ)*x^4 + (11136:ℝ)*x^5 + (-8192:ℝ)*x^6 + (2048:ℝ)*x^7 + (-256:ℝ)*x^8) = (1152:ℝ)*x^2*(1-x)^6 + (9088:ℝ)*x^3*(1-x)^5 + (20096:ℝ)*x^4*(1-x)^4 + (23680:ℝ)*x^5*(1-x)^3 + (15872:ℝ)*x^6*(1-x)^2 + (4608:ℝ)*x^7*(1-x)^1 := by ring
  rw [key]
  linarith [T0, T1, T2, T3, T4, T5]

end KWHardK2094
