import SmallValueGradient

noncomputable section
namespace KWSmallValueGradient
open KWA3ScalarForcingHolder KWA3ScalarSchauder Set
open KWA3ScalarRescaleDefs (spatialDeriv hessian laplacian)
open KWScalarAffineJets
open KWScalarSchauderGradient (canonicalGradient)
open scoped ContDiff

def halfPull (a : Spatial) (f : Spatial → ℝ) (z : Spatial) : ℝ := f (a+(1/2:ℝ) • z)
def halfCoefficient (a : Spatial) (q : Spatial → ℝ) (z : Spatial) : ℝ := (1/4:ℝ)*q (a+(1/2:ℝ) • z)

theorem half_maps (a : Spatial) (ha : a∈innerScalarBall) :
    MapsTo (fun z : Spatial => a+(1/2:ℝ) • z) scalarBall scalarBall := by
  intro z hz
  have ha' : ‖a‖<(1/8:ℝ) := by simpa [innerScalarBall,Metric.mem_ball] using ha
  have hz' : ‖z‖<(1/4:ℝ) := by simpa [scalarBall,Metric.mem_ball] using hz
  change dist (a+(1/2:ℝ) • z) 0<(1/4:ℝ)
  rw [dist_zero_right]
  have h := norm_add_le a ((1/2:ℝ) • z)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  linarith

theorem half_coefficient_bounds (a : Spatial) (ha : a∈innerScalarBall)
    (q : Spatial → ℝ) (Q : ℝ) (hQ : 0≤Q)
    (hq : ∀z∈scalarBall, |q z|≤Q)
    (hql : ∀z∈scalarBall, ∀w∈scalarBall, |q z-q w|≤Q*dist z w) :
    (∀z∈scalarBall, |halfCoefficient a q z|≤Q) ∧
    (∀z∈scalarBall,∀w∈scalarBall,
      |halfCoefficient a q z-halfCoefficient a q w|≤Q*dist z w) := by
  constructor
  · intro z hz
    dsimp [halfCoefficient]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    nlinarith [hq _ (half_maps a ha hz)]
  · intro z hz w hw
    have he : dist (a+(1/2:ℝ) • z) (a+(1/2:ℝ) • w)=(1/2:ℝ)*dist z w := by
      rw [dist_eq_norm,show a+(1/2:ℝ) • z-(a+(1/2:ℝ) • w)=(1/2:ℝ) • (z-w) by module,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),dist_eq_norm]
    have h := hql _ (half_maps a ha hz) _ (half_maps a ha hw)
    rw [he] at h
    change |(1/4:ℝ)*q (a+(1/2:ℝ) • z)-(1/4:ℝ)*q (a+(1/2:ℝ) • w)|≤_
    rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    nlinarith [mul_nonneg hQ (dist_nonneg (x:=z) (y:=w))]

theorem half_equation (a : Spatial) (ha : a∈innerScalarBall) (f q : Spatial → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall)
    (hpde : ∀z∈scalarBall,laplacian f z=q z*(1-Real.exp (-2*f z))) :
    ∀z∈scalarBall,laplacian (halfPull a f) z=
      halfCoefficient a q z*(1-Real.exp (-2*halfPull a f z)) := by
  intro z hz
  change laplacian (fun w => f (a+(1/2:ℝ) • w)) z=_
  rw [affine_laplacian scalarBall Metric.isOpen_ball f hf a (1/2) z (half_maps a ha hz),
    hpde _ (half_maps a ha hz)]
  dsimp [halfCoefficient,halfPull]
  ring

theorem small_value_inner_gradient_bound (hSch : ClassicalScalarSchauder)
    (M A Q : ℝ) (hM : 0≤M) (hA : 0≤A) (hQ : 0≤Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ S : ℝ, 0≤S → ∀ f q : Spatial → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall →
      (∀z∈scalarBall, |f z|≤M) → (∀z∈scalarBall, |f z|≤A*S) →
      (∀z∈scalarBall, |q z|≤Q) →
      (∀z∈scalarBall, ∀w∈scalarBall, |q z-q w|≤Q*dist z w) →
      (∀z∈scalarBall, laplacian f z=q z*(1-Real.exp (-2*f z))) →
      ∀a∈innerScalarBall, ‖canonicalGradient f a‖≤C*S := by
  obtain ⟨C,hC,hEstimate⟩ := small_value_gradient_bound hSch M A Q hM hA hQ
  refine ⟨2*C,by positivity,?_⟩
  intro S hS f q hf hfm hfv hq hql hpde a ha
  have hcoeff := half_coefficient_bounds a ha q Q hQ hq hql
  have h := hEstimate S hS (halfPull a f) (halfCoefficient a q)
    (hf.comp (affine_smooth a (1/2)).contDiffOn (half_maps a ha))
    (fun z hz => hfm _ (half_maps a ha hz)) (fun z hz => hfv _ (half_maps a ha hz))
    hcoeff.1 hcoeff.2 (half_equation a ha f q hf hpde)
  have he : ‖canonicalGradient (halfPull a f) 0‖=(1/2:ℝ)*‖canonicalGradient f a‖ := by
    change ‖fun i => spatialDeriv (fun w => f (a+(1/2:ℝ) • w)) 0 i‖=_
    have hmem := half_maps a ha (show (0:Spatial)∈scalarBall by norm_num [scalarBall])
    rw [affine_gradient f a (1/2) 0
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp))]
    simp only [smul_zero,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    rfl
  rw [he] at h
  nlinarith only [h]

end KWSmallValueGradient
