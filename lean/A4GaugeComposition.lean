import A4QuaternionCurve
import Mathlib.Tactic.NoncommRing

/-! Actual matrix-curve gauge composition. Inverses and derivatives are
ordinary matrix equalities; no prescribed connection or holonomy is assumed. -/
noncomputable section
namespace KWA4GaugeComposition
open KWSU2Coordinates
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

private theorem matrix_mul_derivative (f g:ℝ→Mat) (df dg:Mat) (t:ℝ)
    (hf:HasDerivAt f df t) (hg:HasDerivAt g dg t) :
    HasDerivAt (fun x=>f x*g x) (df*g t+f t*dg) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h:=HasDerivAt.sum (u:=Finset.univ) (fun k _=>
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg k) j)))
  simpa [Matrix.mul_apply,Finset.sum_add_distrib] using h

private theorem inverse_derivative (f g:ℝ→Mat) (df dg:Mat) (t:ℝ)
    (hf:HasDerivAt f df t) (hg:HasDerivAt g dg t)
    (hi:∀x,f x*g x=1) : df*g t=-(f t*dg) := by
  have h:=matrix_mul_derivative f g df dg t hf hg
  have he:(fun x=>f x*g x)=(fun _:ℝ=>(1:Mat)):=funext hi
  rw [he] at h
  have hz:=h.unique (hasDerivAt_const t (1:Mat))
  exact eq_neg_of_add_eq_zero_left hz

private theorem gauge_algebra (h j q r dh dj dq dr:Mat)
    (_hj:h*j=1) (jh:j*h=1) (rq:r*q=1)
    (djh:dj*h=-(j*dh)) (drq:dr*q=-(r*dq)) :
    (h*r*j)*(-dh*j)*(h*q*j)-
      (dh*r*j+h*dr*j+h*r*dj)*(h*q*j)=h*r*dq*j-dh*j := by
  have jhs (x:Mat):j*(h*x)=x := by rw [←Matrix.mul_assoc,jh,one_mul]
  have rqs (x:Mat):r*(q*x)=x := by rw [←Matrix.mul_assoc,rq,one_mul]
  have hh : (h*r*j)*(-dh*j)*(h*q*j)=-(h*r*j*dh*q*j) := by
    simp [Matrix.mul_assoc,jhs]
  have hfirst:(dh*r*j)*(h*q*j)=dh*j := by
    simp [Matrix.mul_assoc,jhs,rqs]
  have hsecond:(h*dr*j)*(h*q*j)=-(h*r*dq*j) := by
    calc
      _=h*(dr*q)*j := by simp [Matrix.mul_assoc,jhs]
      _=_ := by rw [drq]; simp [Matrix.mul_assoc]
  have hthird:(h*r*dj)*(h*q*j)=-(h*r*j*dh*q*j) := by
    calc
      _=h*r*(dj*h)*q*j := by simp [Matrix.mul_assoc]
      _=_ := by rw [djh]; simp [Matrix.mul_assoc]
  rw [hh,add_mul,add_mul,hfirst,hsecond,hthird]
  abel

/-- A genuine derivative identity for the constructed change of gauge.
The factors are actual mutually inverse curves; no flatness is a premise. -/
theorem actual_gauge_composition (h j q r:ℝ→Mat) (t:ℝ)
    (hh:DifferentiableAt ℝ h t) (hj:DifferentiableAt ℝ j t)
    (hq:DifferentiableAt ℝ q t) (hr:DifferentiableAt ℝ r t)
    (hij:∀x,h x*j x=1) (hji:∀x,j x*h x=1)
    (hrq:∀x,r x*q x=1) :
    let k:=fun x=>h x*r x*j x
    k t*(-deriv h t*j t)*(h t*q t*j t)-deriv k t*(h t*q t*j t)=
      h t*r t*deriv q t*j t-deriv h t*j t := by
  dsimp only
  have hk:=matrix_mul_derivative (fun x=>h x*r x) j
    (deriv h t*r t+h t*deriv r t) (deriv j t) t
    (matrix_mul_derivative h r _ _ t hh.hasDerivAt hr.hasDerivAt) hj.hasDerivAt
  rw [hk.deriv]
  simpa only [add_mul] using gauge_algebra _ _ _ _ _ _ _ _ (hij t) (hji t) (hrq t)
    (inverse_derivative j h _ _ t hj.hasDerivAt hh.hasDerivAt hji)
    (inverse_derivative r q _ _ t hr.hasDerivAt hq.hasDerivAt hrq)

end KWA4GaugeComposition
