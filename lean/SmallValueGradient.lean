import SmallValueGradientForcing
import ScalarSchauderGradientCenter
import ScalarWeightedMaximum

/-! Quantitative scalar gradient decay from small values, the actual PDE,
and the retained Schauder theorem. The finite auxiliary gradient maximum
is proved to satisfy an absorbable inequality; it is never assumed bounded
independently of the scalar. Coefficients need only raw Lipschitz bounds. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KWSmallValueGradient
open KWA3ScalarForcingHolder KWA3ScalarSchauder Set
open KWA3ScalarRescaleDefs (spatialDeriv hessian laplacian)
open KWA3ScalarFirstJetLipschitz KWScalarAffineJets KWScalarWeightedMaximum
open KWScalarSchauderGradient (canonicalGradient center_gradient_from_hessian)
open scoped ContDiff

theorem small_value_gradient_bound (hSch : ClassicalScalarSchauder)
    (M0 A Q : ℝ) (hM0 : 0≤M0) (hA : 0≤A) (hQ : 0≤Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ S : ℝ, 0≤S → ∀ f q : Spatial → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall →
      (∀z∈scalarBall, |f z|≤M0) →
      (∀z∈scalarBall, |f z|≤A*S) →
      (∀z∈scalarBall, |q z|≤Q) →
      (∀z∈scalarBall, ∀w∈scalarBall, |q z-q w|≤Q*dist z w) →
      (∀z∈scalarBall, laplacian f z=q z*(1-Real.exp (-2*f z))) →
      ‖canonicalGradient f 0‖≤C*S := by
  obtain ⟨D,hD,hEstimate⟩ := hSch
  let B := D*(2*Real.exp (2*M0))*Q
  have hB : 0≤B := by dsimp [B]; positivity
  let theta : ℝ := 1/(16*(B+1))
  have ht : 0<theta := by dsimp [theta]; positivity
  have hte : theta*(16*(B+1))=1 := by
    dsimp [theta]
    exact div_mul_cancel₀ _ (by positivity)
  have ht16 : theta≤1/16 := by nlinarith
  have ht1 : theta≤1 := by linarith
  have hbt : B*theta≤1/16 := by nlinarith
  have habs : 6*B*theta^2≤1/2 := by nlinarith [mul_le_mul_of_nonneg_left hbt ht.le]
  let C := 16*((32+D)*A+2*B*A)/theta
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro S hS f q hf hfm hfv hqv hqlip hpde
  by_cases hz : ‖canonicalGradient f 0‖=0
  · rw [hz]
    dsimp [C]; positivity
  have hfg := gradient_smoothOn scalarBall Metric.isOpen_ball f hf
  have hclosed : Metric.closedBall (0:Spatial) (1/8) ⊆ scalarBall := by
    intro z hz
    simp only [Metric.mem_closedBall,scalarBall,Metric.mem_ball,dist_zero_right] at hz ⊢
    linarith
  obtain ⟨M,hM,a,d,hd,hdR,hde,ha,hMe,hcenterMax,hlocal⟩ :=
    exists_weighted_maximum (canonicalGradient f)
      (hfg.continuousOn.mono hclosed) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  let r := theta*d
  have hr : 0<r := mul_pos ht hd
  have hd1 : d≤1 := by linarith
  have hrtheta : r≤theta := by dsimp [r]; nlinarith
  have hr2 : r^2≤theta^2 := pow_le_pow_left₀ hr.le hrtheta 2
  have hr3 : r^3≤theta^3 := pow_le_pow_left₀ hr.le hrtheta 3
  have hmaps (z : Spatial) (hz : z∈scalarBall) : a+r • z∈scalarBall :=
    hclosed (hlocal theta ht ht1 z hz).1
  let W : Spatial → ℝ := fun z => f (a+r • z)
  let qW : Spatial → ℝ := fun z => r^2*q (a+r • z)
  have hWs : ContDiffOn ℝ (∞ : WithTop ℕ∞) W scalarBall :=
    hf.comp (affine_smooth a r).contDiffOn hmaps
  have hWm : ∀z∈scalarBall, |W z|≤M0 := fun z hz => hfm _ (hmaps z hz)
  have hWv : ∀z∈scalarBall, |W z|≤A*S := fun z hz => hfv _ (hmaps z hz)
  have hWg (z : Spatial) (hz : z∈scalarBall) :
      ‖canonicalGradient W z‖≤2*theta*M := by
    change ‖fun i => spatialDeriv (fun w => f (a+r • w)) z i‖≤2*theta*M
    rw [affine_gradient f a r z
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hmaps z hz))).differentiableAt (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (hlocal theta ht ht1 z hz).2
  have hWlip : ∀z∈scalarBall, ∀w∈scalarBall,
      |W z-W w|≤(6*theta*M)*dist z w := by
    have h := lipschitz_of_basis_derivatives scalarBall (convex_ball 0 (1/4))
      W (2*theta*M) (by positivity)
      (fun z hz => (hWs.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz i => by
        rw [←spatialDeriv_eq_fderiv ((hWs.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) i]
        exact (norm_le_pi_norm (canonicalGradient W z) i).trans (hWg z hz))
    simpa only [show 3*(2*theta*M)=6*theta*M by ring] using h
  have hqWv : ∀z∈scalarBall, |qW z|≤theta^2*Q := by
    intro z hz
    dsimp [qW]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (hqv _ (hmaps z hz)) (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_right hr2 hQ)
  have hqWlip : ∀z∈scalarBall, ∀w∈scalarBall,
      |qW z-qW w|≤(theta^3*Q)*dist z w := by
    intro z hz w hw
    have he : dist (a+r • z) (a+r • w)=r*dist z w := by
      rw [dist_eq_norm,show a+r • z-(a+r • w)=r • (z-w) by module,
        norm_smul,Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm]
    change |r^2*q (a+r • z)-r^2*q (a+r • w)|≤_
    rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ r^2*(Q*dist (a+r • z) (a+r • w)) :=
        mul_le_mul_of_nonneg_left (hqlip _ (hmaps z hz) _ (hmaps w hw)) (sq_nonneg r)
      _ = (r^3*Q)*dist z w := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr3 hQ) dist_nonneg
  have hWpde : ∀z∈scalarBall, laplacian W z=qW z*(1-Real.exp (-2*W z)) := by
    intro z hz
    rw [affine_laplacian scalarBall Metric.isOpen_ball f hf a r z (hmaps z hz),hpde _ (hmaps z hz)]
    dsimp [qW,W]
    ring
  let F := smallForcingBound M0 A S (theta^2*Q) (theta^3*Q) (6*theta*M)
  have hF : 0≤F := by dsimp [F,smallForcingBound]; positivity
  have hsource := small_forcing_holder M0 A S (theta^2*Q) (theta^3*Q) (6*theta*M)
    hM0 hA hS (by positivity) (by positivity) (by positivity) W qW hWm hWv hqWv hWlip hqWlip
  have hH := (hEstimate W hWs (fun z => qW z*(1-Real.exp (-2*W z))) hWpde
    (A*S) F (mul_nonneg hA hS) hF hWv hsource.1 hsource.2).1
  have hcenter := center_gradient_from_hessian W hWs (A*S) (D*(A*S+F))
    (mul_nonneg hA hS) (by positivity) hWv hH
  have hc : ‖canonicalGradient W 0‖=theta*M := by
    change ‖fun i => spatialDeriv (fun w => f (a+r • w)) 0 i‖=theta*M
    rw [affine_gradient f a r 0
      (by simpa using (hf.contDiffAt (Metric.isOpen_ball.mem_nhds ha)).differentiableAt (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simp only [smul_zero,add_zero]
    rw [hMe]
    change (theta*d)*‖canonicalGradient f a‖=theta*(d*‖canonicalGradient f a‖)
    ring
  rw [hc] at hcenter
  have hfexpand : D*F=B*A*S*theta^2+B*A*S*theta^3+6*B*theta^3*M := by
    dsimp [F,smallForcingBound,B]
    ring
  have hpow : theta^3≤theta^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht1 (sq_nonneg theta)]
  have hfupper : D*F≤2*B*A*S*theta^2+6*B*theta^3*M := by
    rw [hfexpand]
    nlinarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hB hA) hS)]
  have hsmall := mul_le_mul_of_nonneg_right habs (mul_nonneg ht.le hM.le)
  have hMbound : theta*M≤2*((32+D)*A+2*B*A)*S := by
    have hth2 : theta^2≤1 := by nlinarith only [mul_self_le_mul_self ht.le ht1]
    have hbsmall := mul_le_mul_of_nonneg_left hth2 (mul_nonneg (mul_nonneg hB hA) hS)
    nlinarith only [hcenter,hfupper,hsmall,hbsmall]
  dsimp [C]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ht).mpr
  nlinarith only [hMbound,mul_le_mul_of_nonneg_left hcenterMax ht.le]

end KWSmallValueGradient
