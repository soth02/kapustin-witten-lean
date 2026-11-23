import OrdinaryValueDecay

/-! The tapered comparison domain lies in an arbitrarily prescribed thin
ordinary collar when its width is chosen below that collar ratio. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarCollarGeometry
open KWCoordinateLaplacian KWTargetApproximation KWTargetOrdinaryBound
open KWTargetOrdinaryScalar KWTargetOrdinaryTaperedGeometry

theorem tapered_ratio (d : Data) (q : BoundaryPoint) (c : ℝ)
    (hd : 0 < rootDistance d q) (hc : 0 < c)
    (p : Point) (hp : p ∈ tapered d q c) :
    0 < rootDistance d (projection p) ∧
      p.2.2 < c*rootDistance d (projection p) := by
  have hg := KWTaperedDomain.ell_geometry (rootDistance d q/4) (q 1) (q 2) p
    (by positivity) hp.1
  have hball : ((projection p) 1-q 1)^2+((projection p) 2-q 2)^2 <
      (rootDistance d q/4)^2 := hg.1
  have hdist := disk_root_distance d q (projection p) hd hball
  have hell : KWTaperedDomain.ell (rootDistance d q/4) (q 1) (q 2) p ≤
      rootDistance d (projection p) := by nlinarith [hg.2]
  refine ⟨by linarith, ?_⟩
  exact hp.2.2.trans_le (mul_le_mul_of_nonneg_left hell hc.le)

theorem center_barrier (d0 x0 w0 y K c beta : ℝ)
    (hd : 0 < d0) (hy : 0 < y) (hc : 0 < c) :
    KWTaperedBarrier.barrier x0 w0 (d0/4) (K/c^beta) beta (x0,w0,y) =
      (K*(8/c)^beta)*(y/d0)^beta := by
  have hell : KWTaperedBarrier.ell x0 w0 (d0/4) (x0,w0,y) = d0/8 := by
    rw [KWTaperedBarrier.ell,KWTaperedDomain.center_height _ _ _ _ (by positivity)]
    ring
  rw [KWTaperedBarrier.quotient_eq x0 w0 (d0/4) (K/c^beta) beta (x0,w0,y) hy
    (by rw [hell]; positivity),hell]
  have hratio : y/(d0/8) = 8*(y/d0) := by ring
  rw [hratio,Real.mul_rpow (by norm_num : (0:ℝ)≤8) (div_pos hy hd).le,
    Real.div_rpow (by norm_num : (0:ℝ)≤8) hc.le]
  ring

end KWScalarCollarGeometry
