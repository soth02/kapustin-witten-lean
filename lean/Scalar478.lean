import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
noncomputable section
namespace KWP6Knot478

theorem exp_guard (h : ℝ) (hh : |h| ≤ 1/2) :
    |Real.exp (-2*h) - 1| ≤ 6*|h| := by
  have hx : |(-2:ℝ)*h| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have he := Real.abs_exp_sub_one_le hx
  rw [abs_mul] at he
  norm_num at he
  simp only [neg_mul] at *
  nlinarith [abs_nonneg h]

theorem exp_upper (h : ℝ) (hh : |h| ≤ 1/2) : Real.exp (-2*h) ≤ 3 := by
  have he := Real.abs_exp_sub_one_le (x := (1:ℝ)) (by norm_num)
  have hb := (abs_le.mp hh).1
  have hm : Real.exp (-2*h) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have ht := (abs_le.mp he).2
  norm_num at ht
  linarith

theorem norm_square_error (v : ℂ) (r : ℝ) (hr : 0 ≤ r) (ht : r ≤ 1/4)
    (hv : ‖v‖ ≤ r) : |‖1+v‖^2 - 1| ≤ (9/4)*r := by
  have hc := abs_norm_sub_norm_le (1+v) (1:ℂ)
  have hone : ‖(1:ℂ)‖ = (1:ℝ) := by simpa only [Nat.cast_one] using (Complex.norm_natCast 1)
  simp only [add_sub_cancel_left, hone] at hc
  have hb := abs_le.mp (hc.trans hv)
  have hn := norm_nonneg (1+v)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (‖1+v‖-1), mul_nonneg hr (sub_nonneg.mpr ht)]

theorem scalar_p6 (h b r : ℝ) (v : ℂ) (hh : |h| ≤ 1/2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 1/4)
    (hv : ‖v‖ ≤ r) :
    |b * (1 - ‖1+v‖^2 * Real.exp (-2*h))| ≤ 6*|h| + 7*r := by
  have he := exp_guard h hh
  have heu := exp_upper h hh
  have hep := Real.exp_nonneg (-2*h)
  have hs := norm_square_error v r hr ht hv
  have hid : 1-‖1+v‖^2*Real.exp (-2*h) =
      (1-Real.exp (-2*h)) - (‖1+v‖^2-1)*Real.exp (-2*h) := by ring
  have he' : |1-Real.exp (-2*h)| ≤ 6*|h| := by rwa [abs_sub_comm]
  have htri := abs_sub (1-Real.exp (-2*h)) ((‖1+v‖^2-1)*Real.exp (-2*h))
  rw [abs_mul, abs_of_nonneg hep] at htri
  have hprod : |‖1+v‖^2-1| * Real.exp (-2*h) ≤ ((9/4)*r)*3 :=
    mul_le_mul hs heu hep (by positivity)
  rw [abs_mul, abs_of_nonneg hb0]
  have hb := mul_le_mul_of_nonneg_right hb1 (abs_nonneg (1-‖1+v‖^2*Real.exp (-2*h)))
  rw [one_mul, hid] at hb
  rw [hid]
  nlinarith

theorem c1_abs_false : ¬ (|1-Real.exp (-2*(-1:ℝ))| ≤ 6*|(-1:ℝ)|) := by
  intro hh
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  norm_num at hh
  have ht := (abs_le.mp hh).1
  linarith

theorem c2_six_to_three_false :
    ¬ (|Real.exp (-2*(-(1/2):ℝ))-1| ≤ 3*|(-(1/2):ℝ)|) := by
  intro hh
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  norm_num at hh
  have ht := (abs_le.mp hh).2
  norm_num [abs_div] at ht
  linarith

theorem c2_seven_to_one_false : ¬ ((27/4:ℝ) ≤ 1) := by norm_num
theorem rounding_seven : (27/4:ℝ) ≤ 7 := by norm_num
end KWP6Knot478
