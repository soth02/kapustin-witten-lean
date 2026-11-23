import ScalarCollarData
import SmallValueGradientJets

/-! The complete actual thin-collar scalar jet estimate, from ScalarData
and the explicitly retained classical scalar Schauder input. All rescaling
and actual derivative identities use the frozen coordinate convention. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarCollarJets
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWTargetScalarResidualInput
open KWA3ScalarRescaleDefs KWA3ScalarRescaledJets KWScalarCollarData
open KWA3ScalarSchauder KWSmallValueGradient KWScalarSchauderGradient
open KWA3ScalarForcingHolder (scalarBall coefficient forcing)

theorem thin_scalar_jets_from_schauder (d : Data) (hs : ScalarData d)
    (hSch : ClassicalScalarSchauder) (beta : ℝ) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ThinScalarJets d beta := by
  apply KWScalarCollarValue.thin_jets_of_derivative_estimates d hs beta hb1 hb2
  obtain ⟨c,hc,hc4,A,hA,hdata⟩ := actual_rescaled_scalar_data d hs beta hb1 hb2
  obtain ⟨Q,hQ,hq,hqlip⟩ := KWA3ScalarForcingHolder.coefficient_uniform
  obtain ⟨C,hC,hest⟩ := small_value_jet_bound hSch A A Q hA hA hQ
  refine ⟨c,hc,hc4,C,hC,?_⟩
  intro q y hy hthin
  let p : Point := extendPoint q y
  have hp : p 3 = y := rfl
  have hpq : boundaryPoint p = q := by ext i; fin_cases i <;> rfl
  obtain ⟨hreg,hsm,hpde,hM,hval,hS,_hS1⟩ := hdata p hy (by simpa [hp,hpq] using hthin)
  have hcenter := hest ((p 3/rootDistance d (boundaryPoint p))^beta) hS
    (rescaledRemainder d p) coefficient hsm hM hval hq hqlip (by
      intro z hz
      rw [hpde z hz]
      rfl)
  have hz : (0:Spatial) ∈ scalarBall := by simp [scalarBall]
  have hgp (i : Fin 3) : y*|gradientError d p i| ≤ C*(y/rootDistance d q)^beta := by
    have hnorm := (norm_le_pi_norm (canonicalGradient (rescaledRemainder d p) 0) i).trans hcenter.1
    change |spatialDeriv (rescaledRemainder d p) 0 i| ≤ _ at hnorm
    rw [rescaled_gradient d hs.1 p 0 (hreg 0 hz) i,center_point,abs_mul,hp,abs_of_pos hy] at hnorm
    simpa [hp,hpq] using hnorm
  have hhp (i j : Fin 3) : y^2*|hessianError d p i j| ≤ C*(y/rootDistance d q)^beta := by
    have hnorm := ((norm_le_pi_norm (hessian (rescaledRemainder d p) 0 i) j).trans
      (norm_le_pi_norm (hessian (rescaledRemainder d p) 0) i)).trans hcenter.2
    change |hessian (rescaledRemainder d p) 0 i j| ≤ _ at hnorm
    rw [rescaled_hessian d hs.1 p 0 (hreg 0 hz) i j,center_point,abs_mul,
      abs_of_nonneg (sq_nonneg (p 3))] at hnorm
    simpa [hp,hpq] using hnorm
  exact ⟨hgp,hhp⟩

theorem thin_scalar_jets_seven_fourths (d : Data) (hs : ScalarData d)
    (hSch : ClassicalScalarSchauder) : ThinScalarJets d (7/4:ℝ) :=
  thin_scalar_jets_from_schauder d hs hSch (7/4) (by norm_num) (by norm_num)

end KWScalarCollarJets
