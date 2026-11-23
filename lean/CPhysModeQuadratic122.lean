import CPhysHighTailBracket106
import CPhysFrameMatrixActionLinearity108

set_option autoImplicit false
open scoped BigOperators
namespace CPhysModeQuadratic122
open KWCPhys363

/-- A scalar calculation; no matrix symmetry or field equation is used. -/
theorem point_mode_square (t : ℝ) (x w : ℂ) :
    ‖Complex.I * (t : ℂ) * x + w‖ ^ 2 =
      t ^ 2 * ‖x‖ ^ 2 + ‖w‖ ^ 2 +
        2 * t * (starRingEnd ℂ x * w).im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem vector_mode_square (t : ℝ) (u w : C24) :
    square (fun k => Complex.I * (t : ℂ) * u k + w k) =
      t ^ 2 * square u + square w +
        2 * t * (∑ k : Fin 24, starRingEnd ℂ (u k) * w k).im := by
  simp only [square, point_mode_square, Finset.sum_add_distrib,
    ← Finset.mul_sum, Complex.im_sum]

theorem pairing_linear (r s : ℝ) (u v w : C24) :
    (∑ k : Fin 24, starRingEnd ℂ (u k) *
      ((r : ℂ) * v k + (s : ℂ) * w k)).im =
      r * (∑ k : Fin 24, starRingEnd ℂ (u k) * v k).im +
      s * (∑ k : Fin 24, starRingEnd ℂ (u k) * w k).im := by
  simp only [Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end CPhysModeQuadratic122
