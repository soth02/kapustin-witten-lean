import RadiusDerivatives

/-! Gradient identities stated using actual coordinate derivatives. -/
namespace KWRadiusGeometry
open KWGeometryBounds KWRadiusDerivatives

theorem gradient_norm_sq (x w y p q : ℝ) (hy : 0 < y) :
    (deriv (fun t => radius t w y p q) x)^2 +
      (deriv (fun t => radius x t y p q) w)^2 +
      (deriv (fun t => radius x w t p q) y)^2 = 1 := by
  rw [deriv_x x w y p q hy, deriv_w x w y p q hy, deriv_y x w y p q hy]
  have hr := radius_pos x w y p q hy
  field_simp [ne_of_gt hr]
  nlinarith [radius_sq x w y p q]

theorem pair_gradient_dot (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (fun t => radius t w y p q) x * deriv (fun t => radius t w y u v) x +
      deriv (fun t => radius x t y p q) w * deriv (fun t => radius x t y u v) w +
      deriv (fun t => radius x w t p q) y * deriv (fun t => radius x w t u v) y =
        ((radius x w y p q)^2 + (radius x w y u v)^2 - ((p-u)^2+(q-v)^2)) /
          (2 * radius x w y p q * radius x w y u v) := by
  rw [deriv_x x w y p q hy, deriv_x x w y u v hy,
      deriv_w x w y p q hy, deriv_w x w y u v hy,
      deriv_y x w y p q hy, deriv_y x w y u v hy]
  have hr := radius_pos x w y p q hy
  have hs := radius_pos x w y u v hy
  field_simp [ne_of_gt hr, ne_of_gt hs]
  rw [← pair_numerator_identity]
  ring

#print axioms gradient_norm_sq
#print axioms pair_gradient_dot
end KWRadiusGeometry
