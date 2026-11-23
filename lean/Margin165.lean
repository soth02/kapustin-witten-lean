import Interior165

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PoissonInterior165

theorem local_margin (x0 x : PoissonC161.E) (hx0 : ‖x0‖ < 1)
    (hx : x ∈ Metric.ball x0 ((1 - ‖x0‖) / 2)) (w : PoissonC161.S) :
    0 < (1 - ‖x0‖) / 2 ∧
    ‖x‖ < (1 + ‖x0‖) / 2 ∧
    (1 - ‖x0‖) / 2 < ‖x - (w : PoissonC161.E)‖ := by
  have hdist : ‖x - x0‖ < (1 - ‖x0‖) / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hnorm := norm_sub_norm_le x x0
  have hw : ‖(w : PoissonC161.E)‖ = 1 := by simpa using w.property
  have hsep := norm_sub_norm_le (w : PoissonC161.E) x
  rw [hw, norm_sub_rev] at hsep
  exact ⟨by linarith, by linarith, by linarith⟩

theorem interior_ne_sphere (x : PoissonC161.E) (hx : ‖x‖ < 1)
    (w : PoissonC161.S) : x ≠ (w : PoissonC161.E) := by
  intro heq
  have hw : ‖(w : PoissonC161.E)‖ = 1 := by simpa using w.property
  rw [heq, hw] at hx
  exact (lt_irrefl (1 : ℝ)) hx

theorem kernel_smooth (w : PoissonC161.S) (x : PoissonC161.E)
    (hx : x ≠ (w : PoissonC161.E)) :
    ContDiffAt ℝ 2 (fun z => PoissonC161.areaKernel z w) x := by
  unfold PoissonC161.areaKernel
  apply (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).div
    (contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).norm ℝ
      (sub_ne_zero.mpr hx)).pow 3))
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

end PoissonInterior165
