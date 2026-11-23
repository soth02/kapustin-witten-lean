import Input3DiscreteInterpolation
import Input3ExteriorHolder
open MeasureTheory GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160
open Input3HolderSlice Input3HolderRadial Input3LocalFourierL2
open private Input3LocalFourierL2.moment_cube from Input3LocalPhysicalMoment
set_option autoImplicit false
noncomputable section
namespace Input3MovingSlice

theorem synthesis {U V : ℝ} (hU : 0<U) (hV : 0<V) : ∃ C : ℝ, 0<C ∧
    ∀ (d a : ℝ), 0<d → 0<a → ∀ (b : Lattice → ℂ), (Summable fun n => ‖b n‖) →
    (∑' n, ‖b n‖^2)≤U*a^2*(d⁻¹)^5 →
    (∀ j : Fin 3, (∑' n, ‖(diff j)^[2] b n‖^2)≤V*a^2*d⁻¹) →
    (∫ r in Q 3, (‖r‖+d)^(1/3:ℝ)*‖F216 b r‖)≤C*a*d^(-(2/3):ℝ) ∧
    (∫ r in Q 3, ‖F216 b r‖)≤C*(a/d) := by
  let A := U/216
  let D := (3/2:ℝ)^4*3*(V/216)
  have hA : 0<A := by dsimp [A]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hfac : 0<factor := by dsimp [factor]; have := unitVolume_pos; positivity
  refine ⟨factor*(Real.sqrt A+Real.sqrt D),by positivity,?_⟩
  intro d a hd ha b hb HR HS
  let F := F216 b
  have hF : Continuous F := synth_cont _ hb
  have hFm : Continuous (moment (fun r => ‖F r‖)) := (continuous_norm.pow 2).mul hF.norm
  have hraw : (∫ r, ‖F r‖^2 ∂cube)≤(A*a^2)*(d⁻¹)^5 := by
    change (∫ r in Q 3, ‖F216 b r‖^2)≤_
    rw [parseval b hb]
    exact (mul_le_mul_of_nonneg_left HR (by norm_num : (0:ℝ)≤1/216)).trans_eq (by dsimp [A]; ring)
  have hcoord (j : Fin 3) : (∫ r, ‖dj j r^2*F r‖^2 ∂cube)≤(V/216)*a^2*d⁻¹ := by
    have h2 := Input3DiscreteInterpolation.diff_abs (Input3DiscreteInterpolation.diff_abs hb j) j
    have hp := parseval ((diff j)^[2] b) h2
    have he (r : Tangent) : F216 ((diff j)^[2] b) r=dj j r^2*F r :=
      (iter_step159 j r 2 b (Summable.of_norm_bounded _ hb (by simp [norm_smul,phase_norm]))).2
    simp_rw [he] at hp
    change (∫ r in Q 3, ‖dj j r^2*F r‖^2)≤_
    rw [hp]
    linarith only [HS j]
  have hmom : (∫ r, moment (fun r => ‖F r‖) r ^2 ∂cube)≤D*a^2*d⁻¹ := by
    apply (Input3LocalFourierL2.moment_cube hF).trans
    rw [Fin.sum_univ_three]
    dsimp only [D]
    nlinarith only [hcoord 0,hcoord 1,hcoord 2]
  have mF := (memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hF.norm.pow 2))
  have mFm := (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 (integrableOn_Q_of_continuous 3 (hFm.pow 2))
  constructor
  · obtain ⟨_,H⟩ := Input3HolderSlice.slice_squared hd (show 0≤A*a^2 by positivity) (show 0≤D*a^2 by positivity)
      (fun r => norm_nonneg (F r)) mF mFm hraw hmom
    rw [Real.sqrt_mul hA.le,Real.sqrt_mul hD.le,Real.sqrt_sq ha.le] at H
    exact H.trans_eq (by ring)
  · apply Input3ExteriorHolder.l1 hd (div_pos ha hd) hA.le hD.le (fun r => norm_nonneg (F r))
      (integrableOn_Q_of_continuous 3 hF.norm) mF mFm
    · apply hraw.trans_eq; ring
    · apply hmom.trans_eq; field_simp; ring

end Input3MovingSlice
