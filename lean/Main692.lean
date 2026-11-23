import Main687
import Main688
set_option autoImplicit false
open KWCoordinateLaplacian KWScalarEnd124
open scoped Topology

namespace KWHBarDU692

theorem second_x (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => u2 t w y)) x =
      ((2*y*(y*(x^2+w^2)+4*y^3/3)-(2*x*y)^2) /
        (y*(x^2+w^2)+4*y^3/3)^2) := by
  have he : deriv (fun t => u2 t w y) =ᶠ[𝓝 x]
      (fun t => 2*t*y / (y*(t^2+w^2)+4*y^3/3)) :=
    Filter.Eventually.of_forall (fun t => (KWHBarUX687.l1a_ux t w y hy).1.deriv)
  exact ((KWHBarUX687.l1a_ux x w y hy).2.congr_of_eventuallyEq he).deriv

theorem second_y (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => u2 x w t)) y =
      ((8*y*(y*(x^2+w^2)+4*y^3/3)-(x^2+w^2+4*y^2)^2) /
        (y*(x^2+w^2)+4*y^3/3)^2) := by
  have he : deriv (fun t => u2 x w t) =ᶠ[𝓝 y]
      (fun t => (x^2+w^2+4*t^2)/(t*(x^2+w^2)+4*t^3/3)) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact (KWHBarUY688.l1a_uy x w t ht).1.deriv
  exact ((KWHBarUY688.l1a_uy x w y hy).2.congr_of_eventuallyEq he).deriv

theorem second_w (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => u2 x t y)) w =
      ((2*y*(y*(x^2+w^2)+4*y^3/3)-(2*w*y)^2) /
        (y*(x^2+w^2)+4*y^3/3)^2) := by
  have he : (fun t => u2 x t y) = (fun t => u2 t x y) :=
    funext (fun t => KWHBarUX687.u2_swap x t y)
  rw [he]
  simpa only [add_comm (w^2) (x^2)] using second_x w x y hy

-- BEGIN DU
theorem l1a_du : ∀ (p : Point), 0 < p.2.2 →
  laplacian (fun q : Point => u2 q.1 q.2.1 q.2.2) p =
    -(p.1^2+p.2.1^2)^2 / (p.2.2*(p.1^2+p.2.1^2)+4*p.2.2^3/3)^2 := by
  rintro ⟨x, w, y⟩ hy
  change deriv (deriv (fun t => u2 t w y)) x +
    deriv (deriv (fun t => u2 x t y)) w +
    deriv (deriv (fun t => u2 x w t)) y = _
  rw [second_x x w y hy, second_w x w y hy, second_y x w y hy]
  have hp : 0 < y*(x^2+w^2)+4*y^3/3 := by positivity
  have hn : y*(x^2+w^2)+4*y^3/3 ≠ 0 := ne_of_gt hp
  dsimp only
  field_simp
  <;> ring
-- END DU

end KWHBarDU692
