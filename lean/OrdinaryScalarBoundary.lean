import OrdinaryScalarBound
import OrdinaryScalarEquation
import TaperedDomain

/-! The actual compact-uniform S3 condition supplies the bottom trace of the
ordinary scalar remainder on a tapered domain. The height-zero rim is included;
no boundary value of the totalized logarithm or derivative estimate is assumed. -/
noncomputable section
namespace KWTargetOrdinaryBoundary
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWTargetOrdinaryScalar KWTaperedDomain
open Set Filter
open scoped Topology

def projection (p : KWCoordinateLaplacian.Point) : BoundaryPoint := ![0,p.1,p.2.1]

/-- The coordinate box contains the closed Euclidean disk of radius d0/4.
Its corners are still strictly closer to the center than either root is. -/
def window (d : Data) (q0 : BoundaryPoint) : Set BoundaryPoint :=
  Icc ![0,q0 1-rootDistance d q0/4,q0 2-rootDistance d q0/4]
      ![0,q0 1+rootDistance d q0/4,q0 2+rootDistance d q0/4]

theorem window_compact (d : Data) (q0 : BoundaryPoint) :
    IsCompact (window d q0) := isCompact_Icc

private theorem window_planar_positive (d : Data) (q0 q : BoundaryPoint)
    (hd0 : 0<rootDistance d q0) (hq : q∈window d q0) (j : Fin 2) :
    0<planarDistance d j q := by
  classical
  have hlo := hq.1 1
  have hhi := hq.2 1
  have wlo := hq.1 2
  have whi := hq.2 2
  change q0 1-rootDistance d q0/4≤q 1 at hlo
  change q 1≤q0 1+rootDistance d q0/4 at hhi
  change q0 2-rootDistance d q0/4≤q 2 at wlo
  change q 2≤q0 2+rootDistance d q0/4 at whi
  have hdx : (q 1-q0 1)^2≤(rootDistance d q0/4)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
  have hdw : (q 2-q0 2)^2≤(rootDistance d q0/4)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr whi) (sub_nonneg.mpr wlo)]
  have hd : rootDistance d q0≤planarDistance d j q0 := by
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  by_contra hn
  have hz : planarDistance d j q=0 :=
    le_antisymm (le_of_not_gt hn) (Real.sqrt_nonneg _)
  have hsq : (planarDistance d j q)^2=(q 1-center d j)^2+(q 2)^2 :=
    Real.sq_sqrt (by positivity)
  have hx : q 1=center d j := by nlinarith [sq_nonneg (q 2)]
  have hw : q 2=0 := by nlinarith [sq_nonneg (q 1-center d j)]
  have hsq0 : (planarDistance d j q0)^2=(q0 1-center d j)^2+(q0 2)^2 :=
    Real.sq_sqrt (by positivity)
  rw [hx] at hdx
  rw [hw] at hdw
  have hbound : (rootDistance d q0)^2≤(planarDistance d j q0)^2 := by nlinarith
  nlinarith [sq_pos_of_pos hd0]

theorem window_ordinary (d : Data) (q0 : BoundaryPoint)
    (hd0 : 0<rootDistance d q0) : window d q0⊆ordinaryBoundary d := by
  intro q hq
  change 0<boundaryModulus d q
  rw [modulus_product]
  exact mul_pos (window_planar_positive d q0 q hd0 hq 0)
    (window_planar_positive d q0 q hd0 hq 1)

private theorem projection_mem_window (d : Data) (q0 : BoundaryPoint) (c : ℝ)
    (hd0 : 0<rootDistance d q0) (p : KWCoordinateLaplacian.Point)
    (hp : p∈domain (rootDistance d q0/4) (q0 1) (q0 2) c) :
    projection p∈window d q0 := by
  have hr : 0<rootDistance d q0/4 := by positivity
  have hb := (ell_geometry _ _ _ p hr hp.1).1
  have hx : -(rootDistance d q0/4)<p.1-q0 1 ∧ p.1-q0 1<rootDistance d q0/4 := by
    constructor <;> nlinarith [sq_nonneg (p.2.1-q0 2)]
  have hw : -(rootDistance d q0/4)<p.2.1-q0 2 ∧ p.2.1-q0 2<rootDistance d q0/4 := by
    constructor <;> nlinarith [sq_nonneg (p.1-q0 1)]
  constructor <;> intro i <;> fin_cases i <;> simp [window,projection] <;> linarith

private theorem domain_in_collar (d : Data) (q0 : BoundaryPoint) (c : ℝ)
    (hd0 : 0<rootDistance d q0) (p : KWCoordinateLaplacian.Point)
    (hp : p∈domain (rootDistance d q0/4) (q0 1) (q0 2) c) : p∈collar d.a := by
  have hq := projection_mem_window d q0 c hd0 p hp
  have h0 := window_planar_positive d q0 (projection p) hd0 hq 0
  have h1 := window_planar_positive d q0 (projection p) hd0 hq 1
  refine ⟨hp.2.1,?_,?_⟩
  · simpa [planarDistance,projection,KWTargetApproximation.center,planarSquare] using Real.sqrt_pos.mp h0
  · simpa [planarDistance,projection,KWTargetApproximation.center,planarSquare] using Real.sqrt_pos.mp h1

/-- The S3 trace holds along every approach through the tapered domain,
including at its height-zero rim. The scalar PDE is not used here. -/
theorem bottom_limit (d : Data) (q0 : BoundaryPoint) (c : ℝ)
    (hS3 : S3 d) (hd0 : 0<rootDistance d q0) (_hc : 0<c) (_hc1 : c≤1)
    (p : KWCoordinateLaplacian.Point) (hyp : p.2.2=0)
    (_hell : 0≤ell (rootDistance d q0/4) (q0 1) (q0 2) p) :
    Tendsto (remainder d)
      (𝓝[domain (rootDistance d q0/4) (q0 1) (q0 2) c] p) (𝓝 0) := by
  let Ω := domain (rootDistance d q0/4) (q0 1) (q0 2) c
  have hheight : Tendsto (fun q : KWCoordinateLaplacian.Point => q.2.2)
      (𝓝[Ω] p) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [hyp] using
        (continuous_snd.snd.tendsto p).mono_left (nhdsWithin_le_nhds : 𝓝[Ω] p≤𝓝 p)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hq.2.1
  have hlim := Metric.tendstoUniformlyOn_iff.mp
    (hS3 (window d q0) (window_compact d q0) (window_ordinary d q0 hd0))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs := hheight.eventually (hlim ε hε)
  filter_upwards [hs,self_mem_nhdsWithin] with q hq hΩ
  have hh := hq (projection q) (projection_mem_window d q0 c hd0 q hΩ)
  rw [remainder_eq_target d q (domain_in_collar d q0 c hd0 q hΩ)]
  simpa [projection,extendPoint,dist_comm] using hh

end KWTargetOrdinaryBoundary
