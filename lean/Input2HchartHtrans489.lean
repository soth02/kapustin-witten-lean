import Input2HchartCV489
import Input2HchartPolar489

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2HchartHtrans489

theorem coord_ball (x : Fin 3 → ℝ) :
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  simp only [Fin.sum_univ_three, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs, one_pow]

theorem ball_coordinate_lintegral (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g x =
      ∫⁻ x in {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1},
        g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x) := by
  have hp := MeasurePreserving.symm (EuclideanSpace.measurableEquiv (Fin 3))
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3))
  have h := hp.setLIntegral_comp_preimage_emb
    (EuclideanSpace.measurableEquiv (Fin 3)).symm.measurableEmbedding g
    (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hs : (EuclideanSpace.measurableEquiv (Fin 3)).symm ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1} := by
    ext x
    exact coord_ball x
  rw [hs] at h
  exact h.symm

theorem htrans_of_measurable (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g)
    (hhom : ∀ (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r →
      g (r • (n : EuclideanSpace ℝ (Fin 3))) = g (n : EuclideanSpace ℝ (Fin 3))) :
    ∫⁻ n, g (n : EuclideanSpace ℝ (Fin 3)) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      3 * ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
            y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1])) := by
  rw [Input2HchartPolar489.toSphere_lintegral_ray g hg hhom,
    ball_coordinate_lintegral g,
    Input2HchartCV489.ball_lintegral_cone_chart]

end Input2HchartHtrans489
