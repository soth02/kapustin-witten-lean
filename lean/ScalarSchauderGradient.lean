import ScalarSchauderGradientCenter
import ScalarWeightedMaximum

/-! A finite interior scalar gradient estimate from the explicitly retained
Schauder input. The auxiliary gradient maximum is attained on a compact
interior cube and is absorbed; it is not a supplied uniform estimate. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KWScalarSchauderGradient
open KWA3ScalarForcingHolder KWA3ScalarSchauder Set
open KWA3ScalarRescaleDefs (spatialDeriv hessian laplacian)
open KWA3ScalarFirstJetLipschitz KWScalarAffineJets KWScalarWeightedMaximum
open scoped ContDiff

theorem scalar_gradient_bound (hSch : ClassicalScalarSchauder)
    (A Q : ℝ) (hA : 0≤A) (hQ : 0≤Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ f q : Spatial → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) q scalarBall →
      (∀z∈scalarBall, |f z|≤A) →
      (∀z∈scalarBall, |q z|≤Q) →
      (∀z∈scalarBall, ‖canonicalGradient q z‖≤Q) →
      (∀z∈scalarBall, laplacian f z=q z*Real.exp (-2*f z)) →
      ‖canonicalGradient f 0‖≤C := by
  obtain ⟨D,hD,hEstimate⟩ := hSch
  let B := D*Real.exp (2*A)*Q
  have hB : 0≤B := by dsimp [B]; positivity
  let theta : ℝ := 1/(16*(B+1))
  have ht : 0<theta := by dsimp [theta]; positivity
  have hte : theta*(16*(B+1))=1 := by
    dsimp [theta]
    exact div_mul_cancel₀ _ (by positivity)
  have ht16 : theta≤1/16 := by nlinarith
  have ht1 : theta≤1 := by linarith
  have hbt : B*theta≤1/16 := by nlinarith
  have habs : 12*B*theta^2≤1/2 := by nlinarith [mul_le_mul_of_nonneg_left hbt ht.le]
  let C := 16*((32+D)*A+4*B)/theta
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro f q hf hq hfv hqv hqg hpde
  by_cases hz : ‖canonicalGradient f 0‖=0
  · rw [hz]
    dsimp [C]; positivity
  have hfg := gradient_smoothOn scalarBall Metric.isOpen_ball f hf
  have hclosed : Metric.closedBall (0:Spatial) (1/8) ⊆ scalarBall := by
    intro z hz
    simp only [Metric.mem_closedBall,scalarBall,Metric.mem_ball,dist_zero_right] at hz ⊢
    linarith
  obtain ⟨M,hM,a,d,hd,hdR,hde,ha,hMe,hM0,hlocal⟩ :=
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
  have hWv : ∀z∈scalarBall, |W z|≤A := fun z hz => hfv _ (hmaps z hz)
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
  have hqlip : ∀z∈scalarBall, ∀w∈scalarBall,
      |q z-q w|≤(3*Q)*dist z w := by
    apply lipschitz_of_basis_derivatives scalarBall (convex_ball 0 (1/4)) q Q hQ
    · intro z hz
      exact (hq.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    · intro z hz i
      rw [←spatialDeriv_eq_fderiv ((hq.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) i]
      exact (norm_le_pi_norm (canonicalGradient q z) i).trans (hqg z hz)
  have hqWv : ∀z∈scalarBall, |qW z|≤theta^2*Q := by
    intro z hz
    dsimp [qW]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (hqv _ (hmaps z hz)) (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_right hr2 hQ)
  have hqWlip : ∀z∈scalarBall, ∀w∈scalarBall,
      |qW z-qW w|≤(3*theta^3*Q)*dist z w := by
    intro z hz w hw
    have he : dist (a+r • z) (a+r • w)=r*dist z w := by
      rw [dist_eq_norm,show a+r • z-(a+r • w)=r • (z-w) by module,
        norm_smul,Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm]
    change |r^2*q (a+r • z)-r^2*q (a+r • w)|≤_
    rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ r^2*((3*Q)*dist (a+r • z) (a+r • w)) :=
        mul_le_mul_of_nonneg_left (hqlip _ (hmaps z hz) _ (hmaps w hw)) (sq_nonneg r)
      _ = (3*r^3*Q)*dist z w := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3 (by norm_num)) hQ) dist_nonneg
  have hWpde : ∀z∈scalarBall, laplacian W z=qW z*Real.exp (-2*W z) := by
    intro z hz
    rw [affine_laplacian scalarBall Metric.isOpen_ball f hf a r z (hmaps z hz),hpde _ (hmaps z hz)]
    dsimp [qW,W]
    ring
  let F := forcingBound A (theta^2*Q) (3*theta^3*Q) (6*theta*M)
  have hF : 0≤F := by dsimp [F,forcingBound]; positivity
  have hsource := exponential_forcing_holder A (theta^2*Q) (3*theta^3*Q) (6*theta*M)
    (by positivity) (by positivity) (by positivity) W qW hWv hqWv hWlip hqWlip
  have hH := (hEstimate W hWs (fun z => qW z*Real.exp (-2*W z)) hWpde A F hA hF
    hWv hsource.1 hsource.2).1
  have hcenter := center_gradient_from_hessian W hWs A (D*(A+F)) hA (by positivity) hWv hH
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
  have hfexpand : D*F=B*theta^2+3*B*theta^3+12*B*theta^3*M := by
    dsimp [F,forcingBound,B]
    ring
  have hpow : theta^3≤theta^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht1 (sq_nonneg theta)]
  have hfupper : D*F≤4*B*theta^2+12*B*theta^3*M := by
    rw [hfexpand]
    nlinarith only [mul_le_mul_of_nonneg_left hpow hB]
  have hsmall := mul_le_mul_of_nonneg_right habs (mul_nonneg ht.le hM.le)
  have hMbound : theta*M≤2*((32+D)*A+4*B) := by
    have hth2 : theta^2≤1 := by nlinarith only [mul_self_le_mul_self ht.le ht1]
    have hbsmall := mul_le_mul_of_nonneg_left hth2 hB
    nlinarith only [hcenter,hfupper,hsmall,hbsmall]
  dsimp [C]
  apply (le_div_iff₀ ht).mpr
  nlinarith only [hMbound,mul_le_mul_of_nonneg_left hM0 ht.le]

end KWScalarSchauderGradient
