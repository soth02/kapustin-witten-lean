import A3ScalarHeightBalls
import A3ScalarFirstJetLipschitz
import A3ScalarRescaledJets
import A3ScalarSchauder
import PackagedScalarImport

noncomputable section
namespace KWA3ActualScalarSchauder
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarResidualInput KWA3ScalarRescaleDefs KWA3ScalarRescaledJets
open KWA3ScalarHeightBalls KWA3ScalarFirstJetLipschitz KWA3ScalarSchauder
open KWA3ScalarForcingHolder (scalarBall forcing forcing_eq_div)
open Set Metric
open scoped ContDiff

/-- The right-hand side required by scalar Schauder is derived from actual
first jets. The only new analytic input is the finite classical estimate. -/
theorem compact_rescaled_hessian (d : Data) (beta : ℝ) (hb : 0 ≤ beta)
    (hI : KWPackagedScalarImport.I0 d beta) (hSch : ClassicalScalarSchauder)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
      ∀ p : Point, boundaryPoint p ∈ K → 0 < p 3 → p 3 < eta →
      (∀z∈scalarBall, transversePoint p (p 3) z ∈ KWA3ScalarRemainderEquation.ordinaryRegion d) ∧
      (∀z∈innerScalarBall,
        ‖hessian (rescaledRemainder d p) z‖ ≤ C*(p 3)^beta) ∧
      (∀z∈innerScalarBall, ∀w∈innerScalarBall,
        ‖hessian (rescaledRemainder d p) z-hessian (rescaledRemainder d p) w‖
          ≤ C*(p 3)^beta*(dist z w)^(1/3:ℝ)) := by
  obtain ⟨A,hA,eta,heta,heta1,hdata⟩ := compact_rescaled_scalar_data d beta hb
    hI.secondOrder K hK ho
  obtain ⟨C,hC,hest⟩ := semilinear_schauder hSch A A (3*A) hA hA (by positivity)
  refine ⟨C,hC,eta,heta,heta1,?_⟩
  intro p hp hy hsmall
  have hd := hdata p hp hy hsmall
  have hreg : ∀ z ∈ scalarBall,
      transversePoint p (p 3) z ∈ KWA3ScalarRemainderEquation.ordinaryRegion d :=
    fun z hz => ⟨(hd z hz).1,(hd z hz).2.1⟩
  refine ⟨hreg,?_⟩
  have hsmooth := rescaled_smooth d hI.base.smooth p scalarBall hreg
  have hdiff : ∀z∈scalarBall, DifferentiableAt ℝ (rescaledRemainder d p) z := by
    intro z hz
    exact ((hsmooth z hz).differentiableWithinAt (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hbasis : ∀z∈scalarBall, ∀i:Fin 3,
      |fderiv ℝ (rescaledRemainder d p) z (Pi.single i 1)| ≤ A*(p 3)^beta := by
    intro z hz i
    rw [←spatialDeriv_eq_fderiv (hdiff z hz) i,
      rescaled_gradient d hI.base.smooth p z (hreg z hz) i,abs_mul,abs_of_pos hy]
    exact (hd z hz).2.2.2 i
  have hlip := lipschitz_of_basis_derivatives scalarBall (convex_ball _ _)
    (rescaledRemainder d p) (A*(p 3)^beta) (by positivity) hdiff hbasis
  apply hest ((p 3)^beta) (Real.rpow_nonneg hy.le _) (rescaledRemainder d p)
    hsmooth
  · intro z hz
    rw [forcing_eq_div]
    exact rescaled_remainder_equation d hI.base.smooth hI.base.equation p z hy.ne' (hreg z hz)
  · intro z hz
    exact (hd z hz).2.2.1.trans (mul_le_of_le_one_right hA
      (Real.rpow_le_one hy.le (hsmall.trans_le heta1).le hb))
  · exact fun z hz => (hd z hz).2.2.1
  · intro z hz w hw
    simpa only [mul_assoc] using hlip z hz w hw

end KWA3ActualScalarSchauder
