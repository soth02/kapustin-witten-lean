import Input3ComparableSquares
import Input3ComparableRaw
import Input3ExteriorHolder
import Input3UniformCollarEnergy
import Input3LocalPhysicalMoment

open MeasureTheory Input3HolderSlice Input3HolderRadial Input3LocalFourierL2
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160
open private Input3LocalFourierL2.moment_cube from Input3LocalPhysicalMoment
set_option autoImplicit false
noncomputable section
namespace Input3ComparableEntries

theorem entry_integral :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y<4 → 0<s → s<4 →
      max y s≤2*min y s → y≠s → ∀ k l : Fin 24,
      (∫ r in Q 3, (‖r‖+|y-s|)^(1/3:ℝ)*‖kernel i y s r k l‖)≤C*(max y s)*|y-s|^(-(2/3):ℝ) := by
  obtain ⟨U,hU,HU⟩ := Input3ComparableRaw.squares
  obtain ⟨V,hV,HV⟩ := Input3ComparableSquares.second
  let D := (3/2:ℝ)^4*3*(V/216)
  let A := U/216
  have hA : 0<A := by dsimp [A]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hfac : 0<factor := by dsimp [factor]; have := unitVolume_pos; positivity
  refine ⟨factor*(Real.sqrt A+Real.sqrt D),by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hor hn k l
  let M := max y s
  let d := |y-s|
  let F := fun r => kernel i y s r k l
  have hF : Continuous F := kernel_cont i hy hy4 hs hs4 hn k l
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have hd : 0<d := abs_pos.2 (sub_ne_zero.2 hn)
  have hFm : Continuous (moment (fun r => ‖F r‖)) := (continuous_norm.pow 2).mul hF.norm
  have hraw : (∫ r, ‖F r‖^2 ∂cube)≤(A*M^2)*(d⁻¹)^5 := by
    change (∫ r in Q 3, ‖kernel i y s r k l‖^2)≤_
    rw [Input3LocalFourierL2.cube_energy i hy hy4 hs hs4 hn]
    have h := (HU i y s hy hy4.le hs hs4.le hn _ (fun n => ⟨norm_nonneg _,Input3UniformModes.entry_le (coeff i y s n) k l⟩)).2
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/216)).trans_eq
    dsimp only [A,M,d]; ring
  have hcoord (j : Fin 3) : (∫ r, ‖dj j r^2*F r‖^2 ∂cube)≤(V/216)*M^2*d⁻¹ := by
    change (∫ r in Q 3, ‖dj j r^2*kernel i y s r k l‖^2)≤_
    rw [cube_diff2_energy i j hy hy4 hs hs4 hn]
    have h := (HV i j y s hy hy4.le hs hs4.le hor hn k l).2
    change (∑' n, ‖((diff j)^[2] (coeff i y s) n) k l‖^2)≤V*M^2*d⁻¹ at h
    linarith
  have hmom : (∫ r, moment (fun r => ‖F r‖) r ^2 ∂cube)≤D*M^2*d⁻¹ := by
    apply (Input3LocalFourierL2.moment_cube hF).trans
    rw [Fin.sum_univ_three]
    dsimp only [D]
    nlinarith only [hcoord 0,hcoord 1,hcoord 2]
  obtain ⟨_,h⟩ := Input3HolderSlice.slice_squared hd (show 0≤A*M^2 by positivity) (show 0≤D*M^2 by positivity)
    (fun r => norm_nonneg (F r))
    ((memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hF.norm.pow 2)))
    ((memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hFm.pow 2))) hraw hmom
  refine h.trans_eq ?_
  rw [Real.sqrt_mul hA.le,Real.sqrt_mul hD.le,Real.sqrt_sq hM.le]
  ring

end Input3ComparableEntries
