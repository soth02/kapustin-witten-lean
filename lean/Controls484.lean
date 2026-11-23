import Regular484
set_option autoImplicit false
namespace KWKnotFrame484
-- c=-a=-1 is the second center. At x=1,w=0,y=1,a=1 the squared radius is 5.
-- These are exact polynomial/logarithmic jet arithmetic, not a ScalarData witness.
theorem model_row_nonzero :
    ((1/(5:ℝ) - 2*2^2/5^2) + (1/5 - 2*0^2/5^2) +
      (-1/1^2 + 1/5 - 2*1^2/5^2) = -(4/5:ℝ)) ∧
    (-(1/(1:ℝ)^2) + 1/5 = -(4/5:ℝ)) ∧ (-(4/5:ℝ) ≠ 0) := by norm_num
-- C1: drop the genuinely three-dimensional 1/Rp^2 term.
theorem drop_radius_term_false :
    ¬ ((1/(5:ℝ) - 2*2^2/5^2) + (1/5 - 2*0^2/5^2) +
      (-1/1^2 + 1/5 - 2*1^2/5^2) = -(1/(1:ℝ)^2)) := by norm_num
-- C2: x=0,w=0,y=1,a=c=1,E=exp(-2h)=1. The potential is 1, Rp^2=2.
theorem frame_rational_true :
    (1:ℝ)^2 * (-(1/(4*1^2*1^2*2)) - (-1/1^2+1/2)) =
      (1/2:ℝ)*(1-|1+(-1)/(2*1)|^2*1) := by
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1+(-1)/(2*1))]
  norm_num
 theorem sign_flipped_frame_false :
    ¬ ((1:ℝ)^2 * (1/(4*1^2*1^2*2) - (-1/1^2+1/2)) =
      (1/2:ℝ)*(1-|1+(-1)/(2*1)|^2*1)) := by
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1+(-1)/(2*1))]
  norm_num
end KWKnotFrame484
