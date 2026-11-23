import Input3HolderSquared
import Input3LocalPhysicalMoment
open MeasureTheory Input3HolderSlice Input3HolderRadial CubeOrthogonality1160
set_option autoImplicit false
noncomputable section
namespace Input3ExteriorHolder

/-- The two geometric powers of M cancel on the whole displacement cell. -/
theorem l1 {M θ U V : ℝ} (hM : 0<M) (ht : 0<θ) (hU : 0≤U) (hV : 0≤V)
    {f : Space → ℝ} (hf0 : ∀ r, 0≤f r) (hfi : Integrable f cube) (hf : MemLp f 2 cube) (hm : MemLp (moment f) 2 cube)
    (hraw : (∫ r, f r^2 ∂cube)≤U*θ^2*(M⁻¹)^3)
    (hmom : (∫ r, moment f r^2 ∂cube)≤V*θ^2*M) :
    (∫ r, f r ∂cube) ≤ factor*(Real.sqrt U+Real.sqrt V)*θ := by
  let A := U*(θ*M)^2
  let B := V*(θ*M)^2
  have h1 : U*θ^2*(M⁻¹)^3=A*(M⁻¹)^5 := by dsimp [A]; field_simp; ring
  have h2 : V*θ^2*M=B*M⁻¹ := by dsimp [B]; field_simp; ring
  obtain ⟨hi,H⟩ := slice_squared hM (by dsimp [A]; positivity) (by dsimp [B]; positivity)
    hf0 hf hm (hraw.trans_eq h1) (hmom.trans_eq h2)
  have htheta := mul_pos ht hM
  have ha : Real.sqrt A=Real.sqrt U*(θ*M) := by dsimp only [A]; rw [Real.sqrt_mul hU,Real.sqrt_sq htheta.le]
  have hb : Real.sqrt B=Real.sqrt V*(θ*M) := by dsimp only [B]; rw [Real.sqrt_mul hV,Real.sqrt_sq htheta.le]
  let e := M^(1/3:ℝ)
  have he : 0<e := Real.rpow_pos_of_pos hM _
  have H' := integral_mono (hfi.const_mul e) hi (fun r => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hM.le (by linarith [norm_nonneg r] : M≤‖r‖+M) (by norm_num : (0:ℝ)≤1/3)) (hf0 r))
  rw [integral_const_mul] at H'
  rw [ha,hb] at H
  have hp : M*M^(-(2/3):ℝ)=e := by
    nth_rw 1 [←Real.rpow_one M]
    rw [←Real.rpow_add hM]; congr 1; norm_num
  apply (le_of_mul_le_mul_left _ he)
  apply H'.trans (H.trans_eq ?_)
  nlinarith only [congrArg (fun q : ℝ => factor*(Real.sqrt U+Real.sqrt V)*θ*q) hp]

end Input3ExteriorHolder
