import Defs454
set_option autoImplicit false
noncomputable section
namespace KWNamed454
open KWCoordinateLaplacian

theorem egrad_rescale (f : Point → ℝ) (q : Point) (r : ℝ) (hr : 0 ≤ r)
    (hx : DifferentiableAt ℝ (xSlice f q) q.1)
    (hw : DifferentiableAt ℝ (wSlice f q) q.2.1)
    (hy : DifferentiableAt ℝ (ySlice f q) q.2.2) :
    egrad (rescale f q r) (0,0,0) = r * egrad f q := by
  have ax : HasDerivAt (fun t : ℝ => q.1+r*t) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add q.1
  have aw : HasDerivAt (fun t : ℝ => q.2.1+r*t) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add q.2.1
  have ay : HasDerivAt (fun t : ℝ => q.2.2+r*t) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add q.2.2
  have dx : deriv (xSlice (rescale f q r) (0,0,0)) 0 = deriv (xSlice f q) q.1 * r := by
    have ht : HasDerivAt (xSlice f q) (deriv (xSlice f q) q.1) (q.1+r*0) := by
      simpa using hx.hasDerivAt
    unfold xSlice rescale
    simpa [xSlice, Function.comp_def] using (ht.comp 0 ax).deriv
  have dw : deriv (wSlice (rescale f q r) (0,0,0)) 0 = deriv (wSlice f q) q.2.1 * r := by
    have ht : HasDerivAt (wSlice f q) (deriv (wSlice f q) q.2.1) (q.2.1+r*0) := by
      simpa using hw.hasDerivAt
    unfold wSlice rescale
    simpa [wSlice, Function.comp_def] using (ht.comp 0 aw).deriv
  have dy : deriv (ySlice (rescale f q r) (0,0,0)) 0 = deriv (ySlice f q) q.2.2 * r := by
    have ht : HasDerivAt (ySlice f q) (deriv (ySlice f q) q.2.2) (q.2.2+r*0) := by
      simpa using hy.hasDerivAt
    unfold ySlice rescale
    simpa [ySlice, Function.comp_def] using (ht.comp 0 ay).deriv
  unfold egrad
  simp only [dx, dw, dy]
  have he (a b c : ℝ) : (a*r)^2+(b*r)^2+(c*r)^2 = r^2*(a^2+b^2+c^2) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

-- The arithmetic composition is owned here; the review-only rc3_seam is not imported.
theorem t4_actual (d : KWTargetApproximation.Data) (j : Fin 2) (dp eta L : ℝ)
    (q : Point) (ha : 0 < d.a) (hdp : 0 < dp) (heta : 0 ≤ eta)
    (hLap : L ≤ (6*(eta+2*dp/d.a)+7*(5/4)*
      (KWEnergyStepC3AK083N361.Rp (KWTargetApproximation.center d j) q/(2*d.a)))/9)
    (hBall : q.2.2*KWEnergyStepC3PT392Bridge416.gradE d j q/4 ≤
      3*(eta+2*dp/d.a)+(5/2)*L) :
    q.2.2*KWEnergyStepC3PT392Bridge416.gradE d j q ≤
      19*(eta+2*dp/d.a)+10*KWEnergyStepC3AK083N361.Rp
        (KWTargetApproximation.center d j) q/(2*d.a) := by
  have hE : 0 ≤ eta+2*dp/d.a := by positivity
  have hR : 0 ≤ KWEnergyStepC3AK083N361.Rp (KWTargetApproximation.center d j) q/(2*d.a) := by
    rw [KWEnergyStepC3PT392Bridge416.Rp_eq]; positivity
  have hh := KWEnergyStepC3P7Grade441.t4_constants _ _ _ L hE hR hLap hBall
  convert hh using 1 <;> ring
end KWNamed454
