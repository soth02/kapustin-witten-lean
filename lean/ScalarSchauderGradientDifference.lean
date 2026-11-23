import ScalarSchauderGradientForcing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace KWScalarSchauderGradient
open Set

/-- First difference at a fixed positive step. Both derivative arrays are
actual HasDerivAt witnesses; no bound on the unknown first derivative is
assumed. This is the elementary bridge from Schauder's Hessian estimate. -/
theorem first_difference_bound (g g' g'' : ℝ → ℝ) (A H : ℝ) (hH : 0≤H)
    (hg : ∀t∈Icc (0:ℝ) (1/16), HasDerivAt g (g' t) t)
    (hg' : ∀t∈Icc (0:ℝ) (1/16), HasDerivAt g' (g'' t) t)
    (h0 : |g 0|≤A) (h1 : |g (1/16)|≤A)
    (h2 : ∀t∈Icc (0:ℝ) (1/16), |g'' t|≤H) :
    |g' 0|≤32*A+H := by
  obtain ⟨c,hc,hgc⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0:ℝ)<1/16)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have hdc : |g' c|≤32*A := by
    rw [hgc,sub_zero,abs_div]
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    norm_num [div_eq_mul_inv]
    have ht := abs_sub (g (1/16)) (g 0)
    linarith
  have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hg' t ht).differentiableAt)
    (fun t ht => by simpa only [(hg' t ht).deriv,Real.norm_eq_abs] using h2 t ht)
    (convex_Icc (0:ℝ) (1/16)) (Ioo_subset_Icc_self hc)
    (show (0:ℝ)∈Icc (0:ℝ) (1/16) by norm_num)
  have hLip' : |g' 0-g' c|≤H*c := by
    simpa only [Real.norm_eq_abs,zero_sub,abs_neg,abs_of_pos hc.1] using hLip
  have ht := abs_add_le (g' 0-g' c) (g' c)
  rw [sub_add_cancel] at ht
  nlinarith [hc.2]

end KWScalarSchauderGradient
