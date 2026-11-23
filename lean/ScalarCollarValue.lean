import ScalarCollarParameters
import ScalarCollarGeometry
import ScalarResidualInput

/-! The second barrier of SCALAR_COLLAR_STANDALONE_015, applied to the actual
scalar solution. The accepted first barrier gives some preliminary exponent;
its uniform smallness allows every desired exponent strictly between 1 and 2.
This is a value estimate only, not ThinScalarJets or a gradient estimate. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarCollarValue
open KWTargetApproximation KWMinimumTarget KWTargetOrdinaryBound
open KWTargetOrdinaryScalar KWTargetOrdinaryTaperedGeometry KWCoordinateLaplacian
open KWScalarCollarParameters KWScalarCollarGeometry

theorem value_decay_every_exponent (d : Data) (hsmooth : ScalarSmooth d)
    (hpde : S1 d) (hS2 : S2 d) (hS3 : S3 d)
    (beta : ℝ) (hbeta : 1 < beta) (hbeta2 : beta < 2) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q : BoundaryPoint, ∀ y : ℝ, 0 < y → y < rho*rootDistance d q →
        |ordinaryRemainder d q y| ≤ C*(y/rootDistance d q)^beta := by
  obtain ⟨beta0,hbeta0,_hbeta02,rho0,hrho0,C0,_hC0,hprelim⟩ :=
    KWTargetOrdinaryDecay.value_decay d hsmooth hpde hS2 hS3
  obtain ⟨eta,heta,hmargin⟩ := response_margin beta hbeta hbeta2
  obtain ⟨rho,hrho,hrho0le,hsmall⟩ := small_ratio beta0 C0 rho0 eta (by linarith) hrho0 heta
  let m : ℝ := 2*Real.exp (-2*eta)
  obtain ⟨c,hc,hc1,hcrho,hbudget⟩ := width_budget beta m rho hbeta hmargin hrho
  obtain ⟨M,hM,hcoarse⟩ := coarse_bound_from_S2 d hS2
  let K : ℝ := M+Real.log 2
  have hK : 0 ≤ K := add_nonneg hM (Real.log_nonneg (by norm_num))
  refine ⟨c/8,by positivity,K*(8/c)^beta,by positivity,?_⟩
  intro q y hy hthin
  have hd0 : 0 < rootDistance d q := by nlinarith
  let r : ℝ := rootDistance d q/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hf (p : Point) (hp : p ∈ tapered d q c) := mem_facts d q c hd0 hc hc1 p hp
  have hbound : ∀ p ∈ tapered d q c, |remainder d p| ≤ K := by
    intro p hp
    have hgeom := hf p hp
    rw [remainder_identity d p hgeom.2.2]
    exact hcoarse (projection p) p.2.2 hgeom.1 hgeom.2.1
  have hresp : ∀ p ∈ tapered d q c, m ≤ KWScalarResponse.response (remainder d p) := by
    intro p hp
    obtain ⟨hdp,hpc⟩ := tapered_ratio d q c hd0 hc p hp
    have hprho : p.2.2 < rho*rootDistance d (projection p) :=
      hpc.trans_le (mul_le_mul_of_nonneg_right hcrho hdp.le)
    have hprho0 : p.2.2 < rho0*rootDistance d (projection p) :=
      hprho.trans_le (mul_le_mul_of_nonneg_right hrho0le hdp.le)
    have hval := hprelim (projection p) p.2.2 hp.2.1 hprho0
    have hsmallval := hsmall (p.2.2/rootDistance d (projection p))
      (div_pos hp.2.1 hdp) ((div_lt_iff₀ hdp).mpr hprho)
    have hetaBound : |remainder d p| ≤ eta := by
      rw [remainder_identity d p (hf p hp).2.2]
      exact hval.trans hsmallval
    exact KWScalarResponse.lower_bound (remainder d p) eta heta.le hetaBound
  have hbarrier : ∀ p ∈ tapered d q c,
      0 ≤ -laplacian (KWTaperedBarrier.barrier (q 1) (q 2) r (K/c^beta) beta) p +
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
  have hcenter : (q 1,q 2,y) ∈ tapered d q c :=
    center_mem d q c y hd0 hy (by nlinarith [hthin])
  have hresult := hcomparison (q 1,q 2,y) hcenter
  rw [center_remainder d q y (hf _ hcenter).2.2] at hresult
  simpa only [r,center_barrier (rootDistance d q) (q 1) (q 2) y K c beta hd0 hy hc]
    using hresult

theorem value_decay_seven_fourths (d : Data) (hs : ScalarData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q : BoundaryPoint, ∀ y : ℝ, 0 < y → y < rho*rootDistance d q →
        |ordinaryRemainder d q y| ≤ C*(y/rootDistance d q)^(7/4:ℝ) :=
  value_decay_every_exponent d hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (7/4) (by norm_num) (by norm_num)

/-- The exact zeroth-order clause of ThinScalarJets, including its upper bound
on the collar width. First and second derivatives are not conclusions here. -/
theorem thin_value_clause (d : Data) (hs : ScalarData d)
    (beta : ℝ) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q : BoundaryPoint, ∀ y : ℝ, 0 < y → y < c*rootDistance d q →
        |ordinaryRemainder d q y| ≤ C*(y/rootDistance d q)^beta := by
  obtain ⟨rho,hrho,C,hC,hvalue⟩ :=
    value_decay_every_exponent d hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 beta hb1 hb2
  refine ⟨min rho (1/4),lt_min hrho (by norm_num),min_le_right _ _,C,hC,?_⟩
  intro q y hy hthin
  have hc : 0 < min rho (1/4:ℝ) := lt_min hrho (by norm_num)
  have hd : 0 < rootDistance d q := by nlinarith
  exact hvalue q y hy (hthin.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left rho (1/4)) hd.le))

/-- Supplying the two remaining derivative clauses suffices: the actual PDE
argument above supplies the value clause on their common narrower collar. -/
theorem thin_jets_of_derivative_estimates (d : Data) (hs : ScalarData d)
    (beta : ℝ) (hb1 : 1 < beta) (hb2 : beta < 2)
    (hder : ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q : BoundaryPoint, ∀ y : ℝ, 0 < y → y < c*rootDistance d q →
        (∀ i : Fin 3, y*|KWTargetScalarResidualInput.gradientError d (extendPoint q y) i|
          ≤ C*(y/rootDistance d q)^beta) ∧
        (∀ i j : Fin 3, y^2*|KWTargetScalarResidualInput.hessianError d (extendPoint q y) i j|
          ≤ C*(y/rootDistance d q)^beta)) :
    KWTargetScalarResidualInput.ThinScalarJets d beta := by
  obtain ⟨cv,hcv,_hcv4,Cv,hCv,hval⟩ := thin_value_clause d hs beta hb1 hb2
  obtain ⟨cd,hcd,hcd4,Cd,hCd,hderiv⟩ := hder
  refine ⟨min cv cd,lt_min hcv hcd,(min_le_right _ _).trans hcd4,Cv+Cd,add_nonneg hCv hCd,?_⟩
  intro q y hy hthin
  have hc : 0 < min cv cd := lt_min hcv hcd
  have hd : 0 < rootDistance d q := by nlinarith
  have hv := hval q y hy (hthin.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left cv cd) hd.le))
  have hds := hderiv q y hy (hthin.trans_le
    (mul_le_mul_of_nonneg_right (min_le_right cv cd) hd.le))
  have hp : 0 ≤ (y/rootDistance d q)^beta := Real.rpow_nonneg (div_pos hy hd).le _
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right (by linarith : Cv ≤ Cv+Cd) hp),?_,?_⟩
  · intro i
    exact (hds.1 i).trans (mul_le_mul_of_nonneg_right (by linarith : Cd ≤ Cv+Cd) hp)
  · intro i j
    exact (hds.2 i j).trans (mul_le_mul_of_nonneg_right (by linarith : Cd ≤ Cv+Cd) hp)

/-- The quadratic endpoint has no positive-width margin in this exact
tapered barrier budget, even at response(0)=2. This does not assert that an
endpoint decay theorem is impossible by another method. -/
theorem endpoint_barrier_budget (c : ℝ) (hc : 0 < c) :
    ¬ ((2:ℝ)*(2-1)+2*(2+2)*c^2 ≤ KWScalarResponse.response 0) := by
  rw [KWScalarResponse.response_zero]
  nlinarith [sq_pos_of_pos hc]

end KWScalarCollarValue
