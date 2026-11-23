import ScalarHessianTransportGeometry

/-! The original083 smooth scalar hypotheses imply the actual Hessian bound
throughout the original inner cube. No Schauder supplier is assumed. This
file does not prove the two-point Hessian Holder conclusion. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianTransport
open KWA3ScalarRescaleDefs KWScalarAffineJets
open KWA3ScalarForcingHolder (scalarBall)
open KWA3ScalarSchauder (innerScalarBall)
open Set Metric
open scoped ContDiff

theorem half_scale_source_holder (a : Spatial) (ha : a∈innerScalarBall)
    (g : Spatial→ℝ) (F : ℝ) (hF : 0≤F)
    (hHolder : ∀z∈scalarBall,∀w∈scalarBall,
      |g z-g w|≤F*(dist z w)^(1/3:ℝ)) :
    ∀z∈scalarBall,∀w∈scalarBall,
      |(1/4:ℝ)*g (a+(1/2:ℝ) • z)-(1/4:ℝ)*g (a+(1/2:ℝ) • w)|
        ≤F*(dist z w)^(1/3:ℝ) := by
  intro z hz w hw
  have hd : dist (a+(1/2:ℝ) • z) (a+(1/2:ℝ) • w)≤dist z w := by
    rw [affine_distance]
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [dist_nonneg (x:=z) (y:=w)]
  have hp := Real.rpow_le_rpow dist_nonneg hd (by norm_num : (0:ℝ)≤1/3)
  have hb := hHolder _ (half_scale_maps a ha z hz) _ (half_scale_maps a ha w hw)
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  calc
    (1/4:ℝ)*|g (a+(1/2:ℝ) • z)-g (a+(1/2:ℝ) • w)|
      ≤(1/4:ℝ)*(F*(dist (a+(1/2:ℝ) • z) (a+(1/2:ℝ) • w))^(1/3:ℝ)) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤(1/4:ℝ)*(F*(dist z w)^(1/3:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hF) (by norm_num)
    _ ≤F*(dist z w)^(1/3:ℝ) := by
      have hn : 0≤F*(dist z w)^(1/3:ℝ) := by positivity
      linarith

/-- The universal constant precedes the scalar and its bounds; the original
coordinate Hessian is bounded at every point of the original inner cube.
This is precisely the first conclusion of the retained scalar Schauder input. -/
theorem actual_scalar_inner_hessian :
    ∃ C : ℝ,0≤C ∧ ∀ f : Spatial→ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall →
      ∀ g : Spatial→ℝ,(∀z∈scalarBall,laplacian f z=g z) →
      ∀ A F : ℝ,0≤A → 0≤F →
      (∀z∈scalarBall,|f z|≤A) →
      (∀z∈scalarBall,|g z|≤F) →
      (∀z∈scalarBall,∀w∈scalarBall,|g z-g w|≤F*(dist z w)^(1/3:ℝ)) →
      ∀z∈innerScalarBall,‖hessian f z‖≤C*(A+F) := by
  obtain ⟨D,hD,hEstimate⟩ := KWActualScalarHessianCenter.actual_scalar_center_hessian
  refine ⟨4*D,by positivity,?_⟩
  intro f hf g hPDE A F hA hF hValue hSource hHolder a ha
  let W : Spatial→ℝ := fun z=>f (a+(1/2:ℝ) • z)
  let q : Spatial→ℝ := fun z=>(1/4:ℝ)*g (a+(1/2:ℝ) • z)
  have hmaps := half_scale_maps a ha
  have hW : ContDiffOn ℝ (∞ : WithTop ℕ∞) W scalarBall :=
    hf.comp (affine_smooth a (1/2)).contDiffOn hmaps
  have hEq : ∀z∈scalarBall,laplacian W z=q z := by
    intro z hz
    change laplacian (fun w=>f (a+(1/2:ℝ) • w)) z=_
    rw [affine_laplacian scalarBall isOpen_ball f hf a (1/2) z (hmaps z hz),
      hPDE _ (hmaps z hz)]
    norm_num [q]
  have hV : ∀z∈scalarBall,|W z|≤A := fun z hz=>hValue _ (hmaps z hz)
  have hQ : ∀z∈scalarBall,|q z|≤F := by
    intro z hz
    have h := hSource _ (hmaps z hz)
    dsimp [q]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith
  have hH := hEstimate W hW q hEq A F hA hF hV hQ
    (half_scale_source_holder a ha g F hF hHolder)
  have ha' : a∈scalarBall := by
    simpa using hmaps 0 (by simp [scalarBall])
  have hNorm := affine_hessian_norm scalarBall isOpen_ball f hf a (1/2) 0
    (by simpa using ha')
  simp only [smul_zero,add_zero] at hNorm
  change ‖hessian (fun z=>f (a+(1/2:ℝ) • z)) 0‖≤D*(A+F) at hH
  rw [hNorm] at hH
  nlinarith

end KWScalarHessianTransport
