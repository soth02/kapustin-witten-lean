import Leaves659
set_option autoImplicit false
open KWCoordinateLaplacian KWScalarEnd124
namespace KWHBarGJ689

theorem rad_deriv (x w y : ℝ) (hr : 0 < rad x w y) :
    HasDerivAt (fun t => rad t w y) (x / rad x w y) x := by
  have hq : x ^ 2 + w ^ 2 + y ^ 2 ≠ 0 := by
    intro h
    simp only [rad, h, Real.sqrt_zero] at hr
    exact (lt_irrefl 0) hr
  have h := (((hasDerivAt_id x).pow 2).add_const (w ^ 2)).add_const (y ^ 2)
  have hs := h.sqrt hq
  convert hs using 1 <;> simp only [rad]
  field_simp
  <;> ring

theorem l1a_gj : ∀ (a C x w y : ℝ), 0 < rad x w y →
  HasDerivAt (fun t => C / rad t w y - 3*a^2 / rad t w y ^ 2)
    (-C*x / rad x w y ^ 3 + 6*a^2*x / rad x w y ^ 4) x ∧
  HasDerivAt (fun t => -C*t / rad t w y ^ 3 + 6*a^2*t / rad t w y ^ 4)
    (-C / rad x w y ^ 3 + 3*C*x^2 / rad x w y ^ 5 +
      6*a^2 / rad x w y ^ 4 - 24*a^2*x^2 / rad x w y ^ 6) x := by
  intro a C x w y hr
  have hn : rad x w y ≠ 0 := ne_of_gt hr
  have hd := rad_deriv x w y hr
  constructor
  · have h := ((hasDerivAt_const x C).div hd hn).sub
      ((hasDerivAt_const x (3*a^2)).div (hd.pow 2) (pow_ne_zero 2 hn))
    convert h using 1
    field_simp
    <;> ring
  · have h := (((hasDerivAt_id x).const_mul (-C)).div (hd.pow 3)
      (pow_ne_zero 3 hn)).add
      (((hasDerivAt_id x).const_mul (6*a^2)).div (hd.pow 4) (pow_ne_zero 4 hn))
    convert h using 1
    field_simp
    <;> ring

theorem rad_swap_xw (x t y : ℝ) : rad x t y = rad t x y := by
  unfold rad
  congr 1
  ring

theorem rad_swap_xy (x w t : ℝ) : rad x w t = rad t w x := by
  unfold rad
  congr 1
  ring

end KWHBarGJ689
