import A3HeightHolder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact zero cancellation and bounded-interval derivative estimates for
the literal scalar nonlinearity. No elliptic regularity is assumed here. -/
noncomputable section
namespace KWA3ScalarNonlinearity
open Set

def nonlinearity (v : ℝ) : ℝ := 1-Real.exp (-2*v)

theorem nonlinearity_zero : nonlinearity 0=0 := by simp [nonlinearity]

theorem nonlinearity_derivative (v : ℝ) :
    HasDerivAt nonlinearity (2*Real.exp (-2*v)) v := by
  convert (hasDerivAt_const v (1 : ℝ)).sub
    (((hasDerivAt_id v).const_mul (-2 : ℝ)).exp) using 1
  simp [nonlinearity]
  ring

theorem nonlinearity_lipschitz (M v w : ℝ) (hv : |v|≤M) (hw : |w|≤M) :
    |nonlinearity v-nonlinearity w|≤(2*Real.exp (2*M))*|v-w| := by
  have hb (x : ℝ) (hx : x∈Icc (-M) M) :
      ‖deriv nonlinearity x‖≤2*Real.exp (2*M) := by
    rw [(nonlinearity_derivative x).deriv,Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hx.1])) (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (nonlinearity_derivative x).differentiableAt) hb (convex_Icc (-M) M)
    (abs_le.mp hw) (abs_le.mp hv)
  simpa only [Real.norm_eq_abs] using h

theorem nonlinearity_value (M v : ℝ) (hM : 0≤M) (hv : |v|≤M) :
    |nonlinearity v|≤(2*Real.exp (2*M))*|v| := by
  simpa only [nonlinearity_zero,sub_zero] using nonlinearity_lipschitz M v 0 hv (by simpa)

end KWA3ScalarNonlinearity
