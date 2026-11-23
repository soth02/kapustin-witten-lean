import A3CriticalL4
import BoundaryConclusions

noncomputable section
namespace KWA3EndExteriorGeometry
open KWTargetPerturbation KWTargetBoundary KWA3EuclideanCoordinates Set

theorem radius_eq_euclidean (p : Point) :
    radius p = ‖(WithLp.equiv 2 Point).symm p‖ := by
  simp [radius,PiLp.norm_eq_of_L2,Real.norm_eq_abs,sq_abs]

theorem radius_continuous : Continuous (radius : Point → ℝ) := by
  have h := (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).norm
  simpa only [←radius_eq_euclidean] using h

theorem component_le_radius (p : Point) (i : Fin 4) : |p i| ≤ radius p := by
  rw [radius_eq_euclidean]
  exact PiLp.norm_apply_le ((WithLp.equiv 2 Point).symm p) i

/-- Every point of the physical height ball escapes in the full four-dimensional
radius. This includes escape in t alone and arbitrarily small positive heights. -/
theorem height_ball_exterior (p q : Point) (_hp : p ∈ halfSpace)
    (hq : q ∈ euclideanBall p (p 3/4)) : (3/4 : ℝ)*radius p < radius q := by
  have ht := norm_sub_norm_le ((WithLp.equiv 2 Point).symm p)
    ((WithLp.equiv 2 Point).symm q)
  rw [norm_sub_rev] at ht
  have he : (WithLp.equiv 2 Point).symm q - (WithLp.equiv 2 Point).symm p =
      (WithLp.equiv 2 Point).symm (q-p) := rfl
  rw [he,←radius_eq_euclidean,←radius_eq_euclidean] at ht
  have hh : p 3 ≤ radius p := (le_abs_self _).trans (component_le_radius p 3)
  change ‖(WithLp.equiv 2 Point).symm (q-p)‖ < p 3/4 at hq
  linarith

theorem height_ball_outside (R : ℝ) (p : Point) (hp : p ∈ halfSpace)
    (hR : (4/3 : ℝ)*R < radius p) :
    ∀ q ∈ euclideanBall p (p 3/4), R < radius q := by
  intro q hq
  have he := height_ball_exterior p q hp hq
  linarith

end KWA3EndExteriorGeometry

