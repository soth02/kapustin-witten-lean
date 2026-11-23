import SmallValueGradientInner

/-! Paired actual first/second scalar derivatives with linear value scale.
The first derivative is proved by finite-maximum absorption. The Hessian
then follows from the retained Schauder theorem on a fixed smaller cube.
No scalar-gradient or scalar-Hessian estimate is a supplied premise. -/
noncomputable section
namespace KWSmallValueGradient
open KWA3ScalarForcingHolder KWA3ScalarSchauder Set
open KWA3ScalarRescaleDefs (spatialDeriv hessian laplacian)
open KWScalarAffineJets KWA3ScalarFirstJetLipschitz
open KWScalarSchauderGradient (canonicalGradient)
open scoped ContDiff

theorem small_value_jet_bound (hSch : ClassicalScalarSchauder)
    (M A Q : ℝ) (hM : 0≤M) (hA : 0≤A) (hQ : 0≤Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ S : ℝ, 0≤S → ∀ f q : Spatial → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall →
      (∀z∈scalarBall, |f z|≤M) → (∀z∈scalarBall, |f z|≤A*S) →
      (∀z∈scalarBall, |q z|≤Q) →
      (∀z∈scalarBall, ∀w∈scalarBall, |q z-q w|≤Q*dist z w) →
      (∀z∈scalarBall, laplacian f z=q z*(1-Real.exp (-2*f z))) →
      ‖canonicalGradient f 0‖≤C*S ∧ ‖hessian f 0‖≤C*S := by
  obtain ⟨G,hG,hGrad⟩ := small_value_inner_gradient_bound hSch M A Q hM hA hQ
  obtain ⟨D,hD,hEstimate⟩ := hSch
  let F := (2*Real.exp (2*M))*(2*A*Q+3*Q*G)
  have hF : 0≤F := by dsimp [F]; positivity
  let C := G+4*D*(A+F)
  have hC : 0≤C := by dsimp [C]; positivity
  have hCG : G≤C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hCH : 4*D*(A+F)≤C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro S hS f q hf hfm hfv hq hql hpde
  have h0 : (0:Spatial)∈innerScalarBall := by norm_num [innerScalarBall]
  have hgrad := hGrad S hS f q hf hfm hfv hq hql hpde
  have hmaps := half_maps 0 h0
  have hinner (z : Spatial) (hz : z∈scalarBall) : (0:Spatial)+(1/2:ℝ) • z∈innerScalarBall := by
    have hz' : ‖z‖<(1/4:ℝ) := by simpa [scalarBall,Metric.mem_ball] using hz
    change dist ((0:Spatial)+(1/2:ℝ) • z) 0<(1/8:ℝ)
    rw [zero_add,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  let W := halfPull 0 f
  let qW := halfCoefficient 0 q
  have hWs : ContDiffOn ℝ (∞ : WithTop ℕ∞) W scalarBall :=
    hf.comp (affine_smooth 0 (1/2)).contDiffOn hmaps
  have hWm : ∀z∈scalarBall, |W z|≤M := fun z hz => hfm _ (hmaps hz)
  have hWv : ∀z∈scalarBall, |W z|≤A*S := fun z hz => hfv _ (hmaps hz)
  have hcoeff := half_coefficient_bounds 0 h0 q Q hQ hq hql
  have hWg (z : Spatial) (hz : z∈scalarBall) : ‖canonicalGradient W z‖≤G*S := by
    change ‖fun i => spatialDeriv (fun w => f ((0:Spatial)+(1/2:ℝ) • w)) z i‖≤G*S
    rw [affine_gradient f 0 (1/2) z
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hmaps hz))).differentiableAt (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have h := hgrad _ (hinner z hz)
    change (1/2:ℝ)*‖canonicalGradient f ((0:Spatial)+(1/2:ℝ) • z)‖≤G*S
    nlinarith only [h,mul_nonneg hG hS]
  have hWlip : ∀z∈scalarBall,∀w∈scalarBall,|W z-W w|≤(3*G*S)*dist z w := by
    have h := lipschitz_of_basis_derivatives scalarBall (convex_ball 0 (1/4)) W (G*S)
      (mul_nonneg hG hS)
      (fun z hz => (hWs.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz i => by
        rw [←spatialDeriv_eq_fderiv ((hWs.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) i]
        exact (norm_le_pi_norm (canonicalGradient W z) i).trans (hWg z hz))
    simpa only [show 3*(G*S)=3*G*S by ring] using h
  have hsource := small_forcing_holder M A S Q Q (3*G*S) hM hA hS hQ hQ
    (by positivity) W qW hWm hWv hcoeff.1 hWlip hcoeff.2
  have heF : smallForcingBound M A S Q Q (3*G*S)=F*S := by
    dsimp [smallForcingBound,F]
    ring
  rw [heF] at hsource
  have hH := (hEstimate W hWs (fun z => qW z*(1-Real.exp (-2*W z)))
    (half_equation 0 h0 f q hf hpde) (A*S) (F*S) (mul_nonneg hA hS)
    (mul_nonneg hF hS) hWv hsource.1 hsource.2).1 0 h0
  have heH : hessian W 0=(1/4:ℝ) • hessian f 0 := by
    ext i j
    change hessian (fun w => f ((0:Spatial)+(1/2:ℝ) • w)) 0 i j=(1/4:ℝ)*hessian f 0 i j
    rw [affine_hessian scalarBall Metric.isOpen_ball f hf 0 (1/2) 0
      (hmaps (show (0:Spatial)∈scalarBall by norm_num [scalarBall])) i j]
    simp only [smul_zero,zero_add,Pi.smul_apply,smul_eq_mul]
    ring
  rw [heH,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at hH
  constructor
  · exact (hgrad 0 h0).trans (mul_le_mul_of_nonneg_right hCG hS)
  · have hbound : ‖hessian f 0‖≤(4*D*(A+F))*S := by nlinarith only [hH]
    exact hbound.trans (mul_le_mul_of_nonneg_right hCH hS)

end KWSmallValueGradient
