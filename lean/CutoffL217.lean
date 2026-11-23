import KerRealPompeiuDisk789

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealCutoffFieldL217
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open KerRealStep5RowA7PompeiuZeroDisk789

theorem cutoff_field_bound_L217 (η : ℝ → ℝ) (η' a x w y L : ℝ) (u : PairValue)
    (hy : 0 < y)
    (hr : y / 2 ≤ planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)))
    (hη : HasDerivAt η η' (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) / y))
    (hηbound : |η'| ≤ L) :
    ‖(((((deriv (fun s : ℝ => η (planeRadius a ((s : ℂ) + Complex.I * (w : ℂ)) / y)) x : ℝ) : ℂ) -
        Complex.I * ((deriv (fun s : ℝ => η (planeRadius a ((x : ℂ) + Complex.I * (s : ℂ)) / y)) w : ℝ) : ℂ)) / 2) /
        ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ))) *
      ((u 0 : ℂ) + Complex.I * (u 1 : ℂ))‖ ≤ (L / y ^ 2) * ‖u‖ := by
  have hrpos : 0 < planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) := by linarith
  have h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt hrpos)
  rw [cutoff_quotient_eq η η' a x w y h hη, norm_mul, pair_complex_norm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
  have hL : 0 ≤ L := le_trans (abs_nonneg η') hηbound
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    htwo, abs_of_pos hy, abs_of_pos hrpos]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hy)).mpr
  have h1 := mul_le_mul_of_nonneg_right hηbound (sq_nonneg y)
  have h2 := mul_nonneg hy.le (show 0 ≤ 2 * planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) - y by linarith)
  nlinarith [mul_nonneg hL h2]

theorem cutoff_field_zero217 (η : ℝ → ℝ) (a x w y : ℝ)
    (h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0)
    (hη : HasDerivAt η 0 (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) / y)) :
    ((((deriv (fun s : ℝ => η (planeRadius a ((s : ℂ) + Complex.I * (w : ℂ)) / y)) x : ℝ) : ℂ) -
        Complex.I * ((deriv (fun s : ℝ => η (planeRadius a ((x : ℂ) + Complex.I * (s : ℂ)) / y)) w : ℝ) : ℂ)) / 2) /
        ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ)) = 0 := by
  rw [cutoff_quotient_eq η 0 a x w y h hη]
  simp

end KerRealCutoffFieldL217
