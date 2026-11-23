import Input3LastFarEstimate
import Input3OriginalL8Inverse
import Input3ZeroWeightNormTransport
open KWTargetPerturbation KWXprimeU1 KWFprime255 KWHmu396 MWLitLprimeCLM775
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3LastFarEstimate

/-- A quantitative moving far kernel estimate at one fixed radius supplies a single
bounded two-sided inverse, in both original norms, and the Fredholm conclusion. -/
theorem physical_inverse {ε D : ℝ} (hε : 0<ε) (H : Movement zeta1197 ε D) :
    ∃ K : ℝ, 0≤K ∧ ∃ R : Fprime →L[ℝ] Xprime,
      ‖R‖ ≤ K ∧ (∀ f, ‖R f‖ ≤ K*‖f‖ ∧ hq 0 0 (R f).val ≤ K*‖f‖) ∧
      R.comp Lprime = ContinuousLinearMap.id ℝ Xprime ∧
      Lprime.comp R = ContinuousLinearMap.id ℝ Fprime ∧
      KWFred371.IsFredholmAtPin Lprime ∧ KWFred371.fredIndex Lprime=0 := by
  obtain ⟨C,hC,hL⟩ := finite_bound hε H
  obtain ⟨R,hr,hl,hri⟩ := Input3OriginalL8Inverse.inverse_eight C hL
  obtain ⟨T,hT,ht⟩ := Input3NormTransport.hq_of_Nx
  let K := max (8*C) (T*(8*C))
  have hK : 0≤K := (show 0≤8*C by positivity).trans (le_max_left ..)
  have hx (f : Fprime) := (hr f).trans (mul_le_mul_of_nonneg_right (le_max_left (8*C) (T*(8*C))) (norm_nonneg _))
  refine ⟨K,hK,R,R.opNorm_le_bound hK hx,fun f => ⟨hx f,?_⟩,hl,hri,Input3OriginalL8Inverse.fredholm_zero C hL⟩
  apply (ht (R f)).trans
  apply (mul_le_mul_of_nonneg_left (hr f) hT.le).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

end Input3LastFarEstimate
