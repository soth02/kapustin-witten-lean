import PointPickingGeometry

/-! Exact four-coordinate norm conversion for the cutoff annulus. -/
set_option autoImplicit false
noncomputable section
namespace KWPointPicking
open KWTargetPerturbation KWHolderCutoffGeometry

theorem euclidean_norm_le_twice_coordinate (p : Point) :
    euclideanNorm p≤2*‖p‖ := by
  have hsum : (euclideanNorm p)^2≤4*‖p‖^2 := by
    unfold euclideanNorm
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑i : Fin 4, ‖(WithLp.equiv 2 Point).symm p i‖^2≤∑_i : Fin 4, ‖p‖^2 :=
        Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_pi_norm p i) 2)
      _ = _ := by simp
  have hn : 0≤euclideanNorm p := norm_nonneg _
  have hp := norm_nonneg p
  nlinarith

theorem euclidean_annulus_coordinate_lower (p q : Point) (r : ℝ)
    (hr : r/2≤euclideanNorm (q-p)) : r/4≤‖q-p‖ := by
  have hnorm := euclidean_norm_le_twice_coordinate (q-p)
  linarith

end KWPointPicking
