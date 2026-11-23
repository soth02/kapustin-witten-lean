import ActualScalarHessianCenter

/-! Exact transport of the original coordinate Hessian and the original Pi
norm cubes. The affine differentiation theorems are the certified089 ones. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianTransport
open KWA3ScalarRescaleDefs KWScalarAffineJets
open KWA3ScalarForcingHolder (scalarBall)
open KWA3ScalarSchauder (innerScalarBall)
open Set Metric
open scoped ContDiff

theorem affine_distance (a : Spatial) (r : ℝ) (z w : Spatial) :
    dist (a+r • z) (a+r • w)=|r| * dist z w := by
  rw [dist_eq_norm,show a+r • z-(a+r • w)=r • (z-w) by module,
    norm_smul,Real.norm_eq_abs,dist_eq_norm]

theorem affine_hessian_array (Ω : Set Spatial) (hΩ : IsOpen Ω)
    (f : Spatial→ℝ) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω)
    (a : Spatial) (r : ℝ) (z : Spatial) (hz : a+r • z∈Ω) :
    hessian (fun w=>f (a+r • w)) z=r^2 • hessian f (a+r • z) := by
  ext i j
  exact affine_hessian Ω hΩ f hf a r z hz i j

theorem affine_hessian_norm (Ω : Set Spatial) (hΩ : IsOpen Ω)
    (f : Spatial→ℝ) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω)
    (a : Spatial) (r : ℝ) (z : Spatial) (hz : a+r • z∈Ω) :
    ‖hessian (fun w=>f (a+r • w)) z‖=r^2*‖hessian f (a+r • z)‖ := by
  rw [affine_hessian_array Ω hΩ f hf a r z hz,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg r)]

theorem half_scale_maps (a : Spatial) (ha : a∈innerScalarBall)
    (z : Spatial) (hz : z∈scalarBall) :
    a+(1/2:ℝ) • z∈scalarBall := by
  simp only [innerScalarBall,scalarBall,mem_ball,dist_zero_right] at ha hz ⊢
  have h := norm_add_le a ((1/2:ℝ) • z)
  rw [norm_smul,Real.norm_eq_abs] at h
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  linarith

theorem half_scale_center (a : Spatial) : a+(1/2:ℝ) • (0:Spatial)=a := by
  simp

end KWScalarHessianTransport
