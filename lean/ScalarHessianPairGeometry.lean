import ScalarHessianPairInterface

noncomputable section
set_option autoImplicit false
namespace KWScalarSchauderAssembly
open KWA3ScalarRescaleDefs KWScalarHessianTransport KWScalarHessianConsumer KWScalarAffineJets
open KWA3ScalarForcingHolder (scalarBall)
open KWA3ScalarSchauder (innerScalarBall)
open Set Metric Filter
open scoped ContDiff Topology

theorem scalar_source_smooth_on (f g : Spatial→ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall)
    (hPDE : ∀u∈scalarBall,laplacian f u=g u) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) g scalarBall := by
  have hh (i j : Fin 3) := spatialDeriv_smoothOn scalarBall isOpen_ball
    (fun u=>spatialDeriv f u i) (spatialDeriv_smoothOn scalarBall isOpen_ball f hf i) j
  have hL : ContDiffOn ℝ (∞ : WithTop ℕ∞) (laplacian f) scalarBall :=
    ((hh 0 0).add (hh 1 1)).add (hh 2 2)
  apply hL.congr
  intro u hu
  exact (hPDE u hu).symm

theorem quarter_scale_maps (z : Spatial) (hz : z∈innerScalarBall)
    (u : Spatial) (hu : u∈scalarBall) : z+(1/4:ℝ) • u∈ball (0:Spatial) (3/16) := by
  simp only [innerScalarBall,scalarBall,mem_ball,dist_zero_right] at hz hu ⊢
  have h := norm_add_le z ((1/4:ℝ) • u)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at h
  linarith

theorem quarter_normalized_support (psi f : Spatial→ℝ)
    (hs : tsupport psi⊆scalarBall) (z : Spatial) (hz : z∈innerScalarBall) :
    tsupport (fun u=>psi (z+(1/4:ℝ) • u)*f (z+(1/4:ℝ) • u))
      ⊆closedBall (0:Spatial) 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro u hu
  have hn : psi (z+(1/4:ℝ) • u)≠0 := by
    intro h
    apply hu
    change psi (z+(1/4:ℝ) • u)*f (z+(1/4:ℝ) • u)=0
    rw [h,zero_mul]
  have hp := hs (subset_tsupport psi hn)
  simp only [scalarBall,innerScalarBall,mem_ball,dist_zero_right] at hp hz
  simp only [mem_closedBall,dist_zero_right]
  have h := norm_sub_le (z+(1/4:ℝ) • u) z
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/4)] at h
  linarith

theorem extension_laplacian_recovery (psi f : Spatial→ℝ)
    (hOne : ∀u∈ball (0:Spatial) (3/16),psi u=1)
    (u : Spatial) (hu : u∈ball (0:Spatial) (3/16)) :
    laplacian (fun v=>psi v*f v) u=laplacian f u := by
  apply laplacian_congr_near
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  simp [hOne v hv]

theorem extension_hessian_recovery (psi f : Spatial→ℝ)
    (hOne : ∀u∈ball (0:Spatial) (3/16),psi u=1)
    (u : Spatial) (hu : u∈ball (0:Spatial) (3/16)) :
    hessian (fun v=>psi v*f v) u=hessian f u := by
  ext i j
  apply hessian_congr_near
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  simp [hOne v hv]

theorem quarter_source_holder (g : Spatial→ℝ) (F : ℝ) (hF : 0≤F)
    (hg : ∀u v,|g u-g v|≤F*(dist u v)^(1/3:ℝ)) (z : Spatial) :
    ∀u v,|(1/16:ℝ)*g (z+(1/4:ℝ) • u)-(1/16:ℝ)*g (z+(1/4:ℝ) • v)|
      ≤F*(dist u v)^(1/3:ℝ) := by
  intro u v
  have hd : dist (z+(1/4:ℝ) • u) (z+(1/4:ℝ) • v)≤dist u v := by
    rw [affine_distance,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith [dist_nonneg (x:=u) (y:=v)]
  have hp := Real.rpow_le_rpow dist_nonneg hd (by norm_num : (0:ℝ)≤1/3)
  have hb := hg (z+(1/4:ℝ) • u) (z+(1/4:ℝ) • v)
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  have h := mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hp hF)) (by norm_num : (0:ℝ)≤1/16)
  have hn : 0≤F*(dist u v)^(1/3:ℝ) := by positivity
  linarith

theorem quarter_center_difference (z w : Spatial) :
    z+(1/4:ℝ) • ((4:ℝ) • (w-z))=w := by module

theorem quarter_pair_distance (z w : Spatial) :
    dist (0:Spatial) ((4:ℝ) • (w-z))=4*dist z w := by
  rw [dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4),
    ←dist_eq_norm,dist_comm]

end KWScalarSchauderAssembly
