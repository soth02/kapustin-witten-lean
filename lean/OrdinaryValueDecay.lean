import OrdinaryTaperedGeometry
import OrdinaryScalarBoundary
import TaperedComparison
import TaperedParameters

/-! The first quantitative ordinary scalar value estimate, proved from the
actual scalar PDE, smoothness, global S2 comparison and locally uniform S3.
The exponent and constants are chosen before every ordinary center. No
gradient estimate, field trace, or elliptic regularity output is assumed. -/
noncomputable section
namespace KWTargetOrdinaryDecay
open KWTargetApproximation KWMinimumTarget KWTargetOrdinaryBound
open KWTargetOrdinaryScalar KWTargetOrdinaryTaperedGeometry KWCoordinateLaplacian
open KWTaperedDomain Set

private theorem center_barrier (d0 x0 w0 y K c beta : ℝ)
    (hd : 0<d0) (hy : 0<y) (hc : 0<c) :
    KWTaperedBarrier.barrier x0 w0 (d0/4) (K/c^beta) beta (x0,w0,y) =
      (K*(8/c)^beta)*(y/d0)^beta := by
  have hell : KWTaperedBarrier.ell x0 w0 (d0/4) (x0,w0,y)=d0/8 := by
    rw [KWTaperedBarrier.ell,KWTaperedDomain.center_height _ _ _ _ (by positivity)]
    ring
  rw [KWTaperedBarrier.quotient_eq x0 w0 (d0/4) (K/c^beta) beta (x0,w0,y) hy
    (by rw [hell]; positivity),hell]
  have hratio : y/(d0/8)=8*(y/d0) := by ring
  rw [hratio,Real.mul_rpow (by norm_num : (0:ℝ)≤8) (div_pos hy hd).le,
    Real.div_rpow (by norm_num : (0:ℝ)≤8) hc.le]
  ring

/-- Uniform first-collar value decay. Unlike the earlier boundary bridges,
this theorem supplies the estimate from S1/S2/S3; the height-scale gradient
estimate is a separate next obligation. -/
theorem value_decay (d : Data) (hsmooth : ScalarSmooth d) (hpde : S1 d)
    (hS2 : S2 d) (hS3 : S3 d) :
    ∃ beta : ℝ, 1<beta ∧ beta<2 ∧ ∃ rho : ℝ, 0<rho ∧
      ∃ C : ℝ, 0≤C ∧ ∀ q : BoundaryPoint, ∀ y : ℝ,
        0<y → y<rho*rootDistance d q →
          |ordinaryRemainder d q y|≤C*(y/rootDistance d q)^beta := by
  obtain ⟨M,hM,hcoarse⟩ := coarse_bound_from_S2 d hS2
  let K := M+Real.log 2
  have hK : 0≤K := add_nonneg hM (Real.log_nonneg (by norm_num))
  let m := 2*Real.exp (-2*K)
  have hm : 0<m := by dsimp [m]; positivity
  obtain ⟨beta,c,hbeta,hbeta2,hc,hc1,hbudget⟩ :=
    KWTaperedParameters.parameters_exist m hm
  refine ⟨beta,hbeta,hbeta2,c/8,by positivity,K*(8/c)^beta,by positivity,?_⟩
  intro q y hy hthin
  have hd0 : 0<rootDistance d q := by nlinarith
  let r := rootDistance d q/4
  have hr : 0<r := by dsimp [r]; positivity
  have hf (p : Point) (hp : p∈tapered d q c) := mem_facts d q c hd0 hc hc1 p hp
  have hbound : ∀p∈tapered d q c, |remainder d p|≤K := by
    intro p hp
    have hgeom := hf p hp
    rw [remainder_identity d p hgeom.2.2]
    exact hcoarse (projection p) p.2.2 hgeom.1 hgeom.2.1
  have hresp : ∀p∈tapered d q c, m≤KWScalarResponse.response (remainder d p) := by
    intro p hp
    exact KWScalarResponse.lower_bound _ K hK (hbound p hp)
  have hbarrier : ∀p∈tapered d q c,
      0≤ -laplacian (KWTaperedBarrier.barrier (q 1) (q 2) r (K/c^beta) beta) p+
        coefficient d p*KWTaperedBarrier.barrier (q 1) (q 2) r (K/c^beta) beta p := by
    intro p hp
    exact KWTaperedBarrier.supersolution (q 1) (q 2) r (K/c^beta) beta c
      (KWScalarResponse.response (remainder d p)) m p hr
      (div_nonneg hK (Real.rpow_nonneg hc.le _)) hbeta hp.2.1 hp.1 hp.2.2.le
      (hresp p hp) hbudget
  have hbottom := KWTargetOrdinaryBoundary.bottom_limit d q c hS3 hd0 hc hc1
  have hcomparison := KWTaperedComparison.comparison r (q 1) (q 2) c K beta hr hc hK
    (remainder d) (coefficient d)
    ((remainder_continuousOn d hsmooth).mono (fun p hp => (hf p hp).2.2))
    (fun p hp => (remainder_equation d hsmooth hpde p (hf p hp).2.2).1)
    hbound hbottom
    (fun p hp => (coefficient_positive d p (hf p hp).2.2).le)
    (fun p hp => remainder_operator d hsmooth hpde p (hf p hp).2.2) hbarrier
  have hcenter : (q 1,q 2,y)∈tapered d q c :=
    center_mem d q c y hd0 hy (by nlinarith [hthin])
  have hresult := hcomparison (q 1,q 2,y) hcenter
  rw [center_remainder d q y (hf _ hcenter).2.2] at hresult
  simpa only [r,center_barrier (rootDistance d q) (q 1) (q 2) y K c beta hd0 hy hc]
    using hresult

end KWTargetOrdinaryDecay
