import Main689
set_option autoImplicit false
open KWCoordinateLaplacian KWScalarEnd124
open scoped Topology
namespace KWHBarDG694

-- The radius guard holds on a neighborhood by the accepted radius derivative.
-- On that neighborhood the displayed first jet equals the actual deriv.
theorem second_x (a C x w y : ℝ) (hr : 0 < rad x w y) :
    deriv (deriv (fun t => C / rad t w y - 3*a^2 / rad t w y ^ 2)) x =
      -C / rad x w y ^ 3 + 3*C*x^2 / rad x w y ^ 5 +
        6*a^2 / rad x w y ^ 4 - 24*a^2*x^2 / rad x w y ^ 6 := by
  have hp : ∀ᶠ t in 𝓝 x, 0 < rad t w y :=
    (KWHBarGJ689.rad_deriv x w y hr).continuousAt.eventually (isOpen_Ioi.mem_nhds hr)
  have he : deriv (fun t => C / rad t w y - 3*a^2 / rad t w y ^ 2) =ᶠ[𝓝 x]
      (fun t => -C*t / rad t w y ^ 3 + 6*a^2*t / rad t w y ^ 4) :=
    hp.mono (fun t ht => (KWHBarGJ689.l1a_gj a C t w y ht).1.deriv)
  exact ((KWHBarGJ689.l1a_gj a C x w y hr).2.congr_of_eventuallyEq he).deriv


theorem l1a_dg : ∀ (a C : ℝ) (p : Point), 0 < rad p.1 p.2.1 p.2.2 →
  laplacian (fun q : Point =>
    C / rad q.1 q.2.1 q.2.2 - 3*a^2 / rad q.1 q.2.1 q.2.2 ^ 2) p =
    -6*a^2 / rad p.1 p.2.1 p.2.2 ^ 4 := by
  intro a C p hr
  rcases p with ⟨x, w, y⟩
  change 0 < rad x w y at hr
  have hx := second_x a C x w y hr
  have hw := second_x a C w x y (by rwa [KWHBarGJ689.rad_swap_xw w x y])
  have hy := second_x a C y w x (by rwa [KWHBarGJ689.rad_swap_xy y w x])
  have hfw : (fun t => C / rad x t y - 3*a^2 / rad x t y ^ 2) =
      (fun t => C / rad t x y - 3*a^2 / rad t x y ^ 2) := by
    funext t
    rw [KWHBarGJ689.rad_swap_xw x t y]
  have hfy : (fun t => C / rad x w t - 3*a^2 / rad x w t ^ 2) =
      (fun t => C / rad t w x - 3*a^2 / rad t w x ^ 2) := by
    funext t
    rw [KWHBarGJ689.rad_swap_xy x w t]
  change deriv (deriv (fun t => C / rad t w y - 3*a^2 / rad t w y ^ 2)) x +
    deriv (deriv (fun t => C / rad x t y - 3*a^2 / rad x t y ^ 2)) w +
    deriv (deriv (fun t => C / rad x w t - 3*a^2 / rad x w t ^ 2)) y = _
  rw [hfw, hfy, hx, hw, hy, KWHBarGJ689.rad_swap_xw w x y,
    KWHBarGJ689.rad_swap_xy y w x]
  calc
    _ = -3*C / rad x w y ^ 3 + 3*C*(x^2+w^2+y^2) / rad x w y ^ 5 +
        18*a^2 / rad x w y ^ 4 - 24*a^2*(x^2+w^2+y^2) / rad x w y ^ 6 := by ring
    _ = _ := by
      rw [← KWScalarEnd124.rad_sq x w y]
      field_simp
      <;> ring

#check l1a_dg
#print axioms l1a_dg
end KWHBarDG694
