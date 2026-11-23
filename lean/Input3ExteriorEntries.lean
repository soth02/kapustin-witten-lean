import Input3ExteriorSquares
import Input3ExteriorHolder
import Input3UniformCollarEnergy
import Input3LocalPhysicalMoment

open MeasureTheory Input3HolderSlice Input3HolderRadial Input3LocalFourierL2
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160
open private Input3LocalFourierL2.moment_cube from Input3LocalPhysicalMoment
set_option autoImplicit false
noncomputable section
namespace Input3ExteriorEntries

theorem entry_integral :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y<4 → 0<s → s<4 →
      (2*s≤y ∨ 2*y≤s) → ∀ k l : Fin 24,
      (∫ r in Q 3, ‖kernel i y s r k l‖)≤C*(min y s/max y s) := by
  obtain ⟨U,hU,HU⟩ := Input3UniformCollarEnergy.cube_bound
  obtain ⟨V,hV,HV⟩ := Input3ExteriorSquares.second
  let D := (3/2:ℝ)^4*3*(V/216)
  have hD : 0<D := by dsimp [D]; positivity
  have hfac : 0<factor := by dsimp [factor]; have := unitVolume_pos; positivity
  refine ⟨factor*(Real.sqrt U+Real.sqrt D),by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hor k l
  have hn : y≠s := by rcases hor with h|h <;> linarith
  let M := max y s
  let θ := min y s/M
  let F := fun r => kernel i y s r k l
  have hF : Continuous F := kernel_cont i hy hy4 hs hs4 hn k l
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have ht : 0<θ := div_pos (lt_min hy hs) hM
  have hFm : Continuous (moment (fun r => ‖F r‖)) := (continuous_norm.pow 2).mul hF.norm
  have hraw := HU i y s hy hy4 hs hs4 hor k l
  have hcoord (j : Fin 3) : (∫ r, ‖dj j r^2*F r‖^2 ∂cube)≤(V/216)*θ^2*M := by
    change (∫ r in Q 3, ‖dj j r^2*kernel i y s r k l‖^2)≤_
    rw [cube_diff2_energy i j hy hy4 hs hs4 hn]
    have h := (HV i j y s hy hy4.le hs hs4.le hor k l).2
    change (∑' n, ‖((diff j)^[2] (coeff i y s) n) k l‖^2)≤V*θ^2*M at h
    linarith
  have hmom : (∫ r, moment (fun r => ‖F r‖) r ^2 ∂cube)≤D*θ^2*M := by
    apply (Input3LocalFourierL2.moment_cube hF).trans
    rw [Fin.sum_univ_three]
    dsimp only [D]
    nlinarith only [hcoord 0,hcoord 1,hcoord 2]
  exact Input3ExteriorHolder.l1 hM ht hU.le hD.le (fun _ => norm_nonneg _)
    (integrableOn_Q_of_continuous 3 hF.norm)
    ((memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hF.norm.pow 2)))
    ((memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hFm.pow 2))) hraw hmom

end Input3ExteriorEntries
