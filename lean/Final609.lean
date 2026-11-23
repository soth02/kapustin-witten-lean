import Assemble609

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWHGrad609
open KWP7Ball459

/-- Coefficient for r = 1 - 2h: ((1-h)^3 - (1-2h)^3)/(h (1-2h)^3) = (3 - 9h + 7h^2)/(1-2h)^3 -> 3
(the step that produces the constant 3 in this route; cf. 602 L19 for r = 1 - h). -/
theorem c2_limit :
    Tendsto (fun h : ℝ => (3 - 9 * h + 7 * h ^ 2) / (1 - 2 * h) ^ 3) (𝓝[>] 0) (𝓝 3) := by
  have hn : Tendsto (fun h : ℝ => 3 - 9 * h + 7 * h ^ 2) (𝓝 0) (𝓝 (3 - 9 * 0 + 7 * 0 ^ 2)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).tendsto 0
  have hd : Tendsto (fun h : ℝ => (1 - 2 * h) ^ 3) (𝓝 0) (𝓝 ((1 - 2 * 0) ^ 3)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow 3).tendsto 0
  have h3 := hn.div hd (by norm_num)
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  convert h3 using 2
  norm_num

/-- 602/578 gradient argument in Lean, CONDITIONAL on the named residual SolidBallMean578.
Disposition scope: (ii) per 602 review (a SolidBallMean578 binder is (ii)). -/
theorem hgrad_of_solidBallMean (hMV : SolidBallMean578) : HarmonicGradientProp := by
  intro v M hM hB hbd
  have hdiff : DifferentiableAt ℝ v 0 :=
    (hB.2.1.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  apply opnorm_of_unit _ (3 * M) (by positivity)
  intro e he
  have hlim : Tendsto (fun h : ℝ => M * ((3 - 9 * h + 7 * h ^ 2) / (1 - 2 * h) ^ 3))
      (𝓝[>] 0) (𝓝 (3 * M)) := by
    rw [mul_comm 3 M]; exact c2_limit.const_mul M
  refine dir_bound v hdiff e _ (3 * M) hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with h hh
  obtain ⟨h0, h1⟩ := hh
  have hc := core_step hMV v M hB hbd e he h h0 h1
  have hr1 : 0 < 1 - 2 * h := by linarith
  have hr : 0 < (1 - 2 * h) ^ 3 := by positivity
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have key : M * ((3 - 9 * h + 7 * h ^ 2) / (1 - 2 * h) ^ 3) * h =
      M * ((1 - 2 * h + h) ^ 3 - (1 - 2 * h) ^ 3) / (1 - 2 * h) ^ 3 := by
    field_simp
    ring
  rw [key, le_div_iff₀ hr]
  exact hc

#print axioms KWHGrad609.core_step
#print axioms KWHGrad609.hgrad_of_solidBallMean
#print axioms KWHGrad609.half_shell
#print axioms KWHGrad609.dir_bound
#print axioms KWHGrad609.opnorm_of_unit

end KWHGrad609
