import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open ComplexConjugate
open scoped InnerProductSpace

namespace Input2B2Identity575

theorem b2_pointwise_identity (a w z r q11 q12 q22 q11' q12' q22' : ℝ)
    (hq11 : q11 = r * w) (hq12 : q12 = a * r) (hq22 : q22 = -(r * z))
    (hq12' : q12' = a * (w - z)) (x0 x1 y0 y1 : ℂ) :
    Complex.normSq (-((r : ℂ) * y1) - (a : ℂ) * x0 + (z : ℂ) * x1) +
        Complex.normSq ((r : ℂ) * y0 + (w : ℂ) * x0 + (a : ℂ) * x1) =
      r ^ 2 * (Complex.normSq y0 + Complex.normSq y1) +
        (a ^ 2 + w ^ 2 - q11') * Complex.normSq x0 +
        (a ^ 2 + z ^ 2 - q22') * Complex.normSq x1 +
        2 * (conj y0 * ((q11 : ℂ) * x0 + (q12 : ℂ) * x1) +
          conj y1 * ((q12 : ℂ) * x0 + (q22 : ℂ) * x1)).re +
        (conj x0 * ((q11' : ℂ) * x0 + (q12' : ℂ) * x1) +
          conj x1 * ((q12' : ℂ) * x0 + (q22' : ℂ) * x1)).re := by
  subst q11 q12 q22 q12'
  simp only [Complex.normSq_apply, map_add, map_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem euc2_norm_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = Complex.normSq (x 0) + Complex.normSq (x 1) := by
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
  simp only [Complex.normSq_eq_norm_sq]

theorem euc2_inner (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪y, x⟫_ℂ = conj (y 0) * x 0 + conj (y 1) * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply]
  ring

end Input2B2Identity575
