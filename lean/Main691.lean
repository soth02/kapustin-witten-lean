import Main687
import Main688
set_option autoImplicit false
open KWCoordinateLaplacian KWScalarEnd124
open scoped Topology
namespace KWHBarUR691

theorem x_regular (x w y : ℝ) (hy : 0 < y) :
    SliceRegular1 (fun t => u2 t w y) x := by
  refine sliceRegular1_of_jets _
    (fun t => 2*t*y / (y*(t^2+w^2)+4*y^3/3)) x _ ?_
    (KWHBarUX687.l1a_ux x w y hy).2
  filter_upwards with t
  exact (KWHBarUX687.l1a_ux t w y hy).1

theorem w_regular (x w y : ℝ) (hy : 0 < y) :
    SliceRegular1 (fun t => u2 x t y) w := by
  have he : (fun t => u2 x t y) = (fun t => u2 t x y) :=
    funext (fun t => KWHBarUX687.u2_swap x t y)
  rw [he]
  exact x_regular w x y hy

-- The y-supplier applies on a neighbourhood, not on the entire real line.
theorem y_first_jet_local (x w y : ℝ) (hy : 0 < y) :
    ∀ᶠ t in 𝓝 y, HasDerivAt (fun s => u2 x w s)
      ((x^2+w^2+4*t^2)/(t*(x^2+w^2)+4*t^3/3)) t := by
  filter_upwards [eventually_gt_nhds hy] with t ht
  exact (KWHBarUY688.l1a_uy x w t ht).1

theorem y_regular (x w y : ℝ) (hy : 0 < y) :
    SliceRegular1 (fun t => u2 x w t) y := by
  exact sliceRegular1_of_jets _ _ _ _ (y_first_jet_local x w y hy)
    (KWHBarUY688.l1a_uy x w y hy).2

-- BEGIN UR
theorem l1a_ur : ∀ (p : Point), 0 < p.2.2 →
  SliceRegular (fun q : Point => u2 q.1 q.2.1 q.2.2) p := by
  intro p hy
  exact ⟨x_regular p.1 p.2.1 p.2.2 hy,
    w_regular p.1 p.2.1 p.2.2 hy, y_regular p.1 p.2.1 p.2.2 hy⟩
-- END UR

end KWHBarUR691
