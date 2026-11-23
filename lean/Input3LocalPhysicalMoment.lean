import Input3LocalCubeEnergy
import Input3SquareSums
import Input3HolderSquared

open MeasureTheory Set
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160 Input3HolderSlice
noncomputable section
namespace Input3LocalFourierL2

private theorem moment_cube {F : Tangent → ℂ} (hF : Continuous F) :
    (∫ r, moment (fun z => ‖F z‖) r ^ 2 ∂cube) ≤
      (3/2:ℝ)^4 * ∑ j : Fin 3, ∫ r, ‖dj j r ^ 2 * F r‖ ^ 2 ∂cube := by
  have hdc (j : Fin 3) : Continuous (dj j) := by unfold dj; fun_prop
  have hdi (j : Fin 3) : Integrable (fun r => ‖dj j r ^ 2 * F r‖ ^ 2) cube :=
    integrableOn_Q_of_continuous 3 (((hdc j).pow 2 |>.mul hF).norm.pow 2)
  have hmi : Integrable (fun r => moment (fun z => ‖F z‖) r^2) cube :=
    integrableOn_Q_of_continuous 3 (((continuous_norm.pow 2).mul hF.norm).pow 2)
  rw [← MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hdi j),← integral_const_mul]
  apply integral_mono_ae hmi ((integrable_finset_sum Finset.univ fun j _ => hdi j).const_mul _)
  apply (ae_restrict_iff' (measurableSet_Q 3)).mpr
  exact ae_of_all _ fun r hr => by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |r j|) Finset.univ_nonempty
    have hn : ‖r‖ ≤ |r j| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun k => by
      simpa only [Real.norm_eq_abs] using hj k (Finset.mem_univ k))
    have hch := phase_lower j r (abs_le.mpr ⟨(hr j).1.le,(hr j).2.le⟩)
    have hpin : ‖r‖ ≤ (3/2:ℝ)*‖dj j r‖ := by linarith
    have hp := pow_le_pow_left₀ (norm_nonneg r) hpin 4
    calc
      _ = ‖r‖^4 * ‖F r‖^2 := by unfold moment; ring
      _ ≤ ((3/2:ℝ)*‖dj j r‖)^4 * ‖F r‖^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = (3/2:ℝ)^4 * ‖dj j r^2 * F r‖^2 := by rw [norm_mul,norm_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖dj j r^2 * F r‖) (Finset.mem_univ j)) (by norm_num)

def entryNorm (i : Fin 5) (y s : ℝ) (k l : Fin 24) (r : Tangent) : ℝ :=
  ‖Input3PhysicalKernel.readout i y s k l r‖

theorem physical_slice_sq (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (i : Fin 5) (y s : ℝ), c ≤ y → y ≤ 4-c →
      c ≤ s → s ≤ 4-c → y ≠ s → ∀ k l : Fin 24,
      MemLp (entryNorm i y s k l) 2 cube ∧ MemLp (moment (entryNorm i y s k l)) 2 cube ∧
      (∫ r, entryNorm i y s k l r ^ 2 ∂cube) ≤ C * (|y-s|⁻¹)^5 ∧
      (∫ r, moment (entryNorm i y s k l) r ^ 2 ∂cube) ≤ D * |y-s|⁻¹ := by
  obtain ⟨U,hU,H⟩ := Input3SquareSums.raw c hc hc2
  obtain ⟨V,hV,G⟩ := Input3SquareSums.second c hc hc2
  refine ⟨U/216, (3/2:ℝ)^4 * 3 * (V/216), by positivity, by positivity, ?_⟩
  intro i y s hy hy4 hs hs4 hne k l
  have hy0 := hc.trans_le hy
  have hs0 := hc.trans_le hs
  have hy' : y < 4 := by linarith
  have hs' : s < 4 := by linarith
  let F := fun r => kernel i y s r k l
  have he : entryNorm i y s k l = fun r => ‖F r‖ := by
    funext r
    rw [entryNorm,Input3PhysicalKernel.readout_eq i hy0 hy' hs0 hs' hne]
  rw [he]
  have hF : Continuous F := kernel_cont i hy0 hy' hs0 hs' hne k l
  have hM : Continuous (moment (fun r => ‖F r‖)) := (continuous_norm.pow 2).mul hF.norm
  refine ⟨(memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hF.norm.pow 2)),
    (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hM.pow 2)), ?_, ?_⟩
  · have H1 := (H i y s hy hy4 hs hs4 hne k l).2
    change (∫ r in Q 3, ‖kernel i y s r k l‖^2) ≤ _
    rw [cube_energy i hy0 hy' hs0 hs' hne]
    linarith
  · have G1 (j : Fin 3) : (∫ r, ‖dj j r ^ 2 * F r‖^2 ∂cube) ≤ (V/216) * |y-s|⁻¹ := by
      change (∫ r in Q 3, ‖dj j r^2 * kernel i y s r k l‖^2) ≤ _
      rw [cube_diff2_energy i j hy0 hy' hs0 hs' hne]
      linarith [(G i j y s hy hy4 hs hs4 hne k l).2]
    apply (moment_cube hF).trans
    rw [Fin.sum_univ_three]
    linarith [G1 0,G1 1,G1 2]

end Input3LocalFourierL2
