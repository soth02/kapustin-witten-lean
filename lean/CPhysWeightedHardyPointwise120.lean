import CPhysData

set_option autoImplicit false
open scoped BigOperators
namespace CPhysWeightedHardyPointwise120
theorem weighted_hardy_complete_square (h : ℝ) (x y : KWCPhys363.C24) :
    KWCPhys363.p h * KWCPhys363.square (y - ((1 / (2 * h) : ℝ) : ℂ) • x) =
      KWCPhys363.p h * KWCPhys363.square y -
        KWCPhys363.p h / h * (∑ k : Fin 24, starRingEnd ℂ (x k) * y k).re +
        KWCPhys363.p h * KWCPhys363.square x / (4 * h ^ 2) := by
  have hc (k : Fin 24) :
      KWCPhys363.p h * ‖y k - ((1 / (2 * h) : ℝ) : ℂ) * x k‖ ^ 2 =
        KWCPhys363.p h * ‖y k‖ ^ 2 -
          KWCPhys363.p h / h * (starRingEnd ℂ (x k) * y k).re +
          KWCPhys363.p h * ‖x k‖ ^ 2 / (4 * h ^ 2) := by
    by_cases hh : h = 0
    · subst h
      simp
    · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      field_simp
      <;> ring
  unfold KWCPhys363.square
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  simp_rw [hc]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, ← Complex.re_sum]
end CPhysWeightedHardyPointwise120
