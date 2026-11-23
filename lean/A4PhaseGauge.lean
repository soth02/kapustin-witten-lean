import A4GaugeComposition
import A4Fixtures

/-! Gauge composition with a real phase curve and genuine unit quaternion
curve. No SO3 extraction or actual bent holonomy is supplied as a premise. -/
noncomputable section
set_option maxHeartbeats 0
namespace KWA4PhaseGauge
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve KWA4Fixtures
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

def axis : Vec := ![1,0,0]
def phaseAction (theta:ℝ) (w:Vec) : Vec :=
  action (Real.cos (theta/2)) ![Real.sin (theta/2),0,0] w

def twist (phi a:ℝ→ℝ) (v:ℝ→Vec) (t:ℝ) : Mat :=
  axisCurve (phi t)*(spin (a t) (v t)).conjTranspose*(axisCurve (phi t)).conjTranspose

private theorem phase_unit (theta:ℝ) :
    (axisCurve theta).conjTranspose*axisCurve theta=1 := by
  apply spin_unitary
  simpa [dot,pow_two,add_comm] using Real.sin_sq_add_cos_sq (theta/2)

private theorem phase_derivative (phi:ℝ→ℝ) (t xi:ℝ) (hp:HasDerivAt phi xi t) :
    HasDerivAt (fun x=>axisCurve (phi x)) (matrix (xi • axis)*axisCurve (phi t)) t := by
  have hc:=((hp.div_const 2).cos)
  have hs:=((hp.div_const 2).sin)
  have hv:HasDerivAt (fun x:ℝ=>![Real.sin (phi x/2),0,0])
      ![Real.cos (phi t/2)*(xi/2),0,0] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hs
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
  have h:=spin_hasDerivAt (fun x=>Real.cos (phi x/2))
    (fun x=>![Real.sin (phi x/2),0,0]) t _ _ hc hv
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisCurve,axis,spin,matrix,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem spin_inverse_differentiable (a:ℝ→ℝ) (v:ℝ→Vec) (t da:ℝ) (dv:Vec)
    (ha:HasDerivAt a da t) (hv:HasDerivAt v dv t) :
    DifferentiableAt ℝ (fun x=>(spin (a x) (v x)).conjTranspose) t := by
  have he:(fun x=>(spin (a x) (v x)).conjTranspose)=(fun x=>spin (a x) (-v x)):=by
    funext x; exact spin_conjTranspose _ _
  rw [he]
  exact (spin_hasDerivAt a (fun x=>-v x) t da (-dv) ha hv.neg).differentiableAt

/-- The actual phase-dependent gauge identity. The unit quaternion is
supplied as an ordinary differentiable curve, not as a claimed frame lift. -/
theorem phase_gauge_identity (phi a:ℝ→ℝ) (v:ℝ→Vec) (t xi da:ℝ) (dv:Vec)
    (hp:HasDerivAt phi xi t) (ha:HasDerivAt a da t) (hv:HasDerivAt v dv t)
    (hu:∀x,a x^2+dot (v x) (v x)=1) :
    twist phi a v t * matrix ((-xi) • axis) * (twist phi a v t).conjTranspose -
      deriv (twist phi a v) t * (twist phi a v t).conjTranspose =
        matrix (phaseAction (phi t) (bodyRate (a t) (v t) da dv)-xi • axis) := by
  let h:ℝ→Mat:=fun x=>axisCurve (phi x)
  let j:ℝ→Mat:=fun x=>(h x).conjTranspose
  let q:ℝ→Mat:=fun x=>spin (a x) (v x)
  let r:ℝ→Mat:=fun x=>(q x).conjTranspose
  have hh:=phase_derivative phi t xi hp
  have hj:DifferentiableAt ℝ j t := by
    apply spin_inverse_differentiable (fun x=>Real.cos (phi x/2))
      (fun x=>![Real.sin (phi x/2),0,0]) t
      (-Real.sin (phi t/2)*(xi/2)) ![Real.cos (phi t/2)*(xi/2),0,0] ((hp.div_const 2).cos)
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ((hp.div_const 2).sin)
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
  have hq:=spin_hasDerivAt a v t da dv ha hv
  have hr:=spin_inverse_differentiable a v t da dv ha hv
  have hji:∀x,j x*h x=1 :=fun x=>phase_unit (phi x)
  have hij:∀x,h x*j x=1 :=fun x=>Matrix.mul_eq_one_comm.mp (hji x)
  have hrq:∀x,r x*q x=1:=fun x=>spin_unitary (a x) (v x) (hu x)
  have ht:∀x,(twist phi a v x).conjTranspose=h x*q x*j x := by
    intro x
    simp [twist,h,q,j,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hd:deriv h t=matrix (xi • axis)*h t:=hh.deriv
  have hb:r t*deriv q t=matrix (bodyRate (a t) (v t) da dv):=
    actual_body_derivative a v t da dv ha hv hu
  have hz: -deriv h t*j t=matrix ((-xi) • axis) := by
    rw [hd,neg_mul,Matrix.mul_assoc,hij t,mul_one]
    rw [show (-xi) • axis=-(xi • axis) by simp]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [matrix,axis] <;> ring
  have hg:=KWA4GaugeComposition.actual_gauge_composition h j q r t
    hh.differentiableAt hj hq.differentiableAt hr hij hji hrq
  change twist phi a v t * (-deriv h t*j t) * (h t*q t*j t) -
      deriv (twist phi a v) t*(h t*q t*j t)=_ at hg
  rw [hz] at hg
  rw [ht]
  rw [hg]
  have hm:h t*r t*deriv q t*j t=matrix (phaseAction (phi t) (bodyRate (a t) (v t) da dv)) := by
    rw [Matrix.mul_assoc (h t) (r t),hb]
    exact spin_conjugation _ _ _
  rw [hm,sub_eq_add_neg,←neg_mul,hz]
  rw [←matrix_add]
  simp [sub_eq_add_neg]


/-- This is the real rotation sending X to cos(phi)X+sin(phi)Y;
it can be written directly using the normalized polynomial phase vectors. -/
theorem phase_action_formula (theta:ℝ) (w:Vec) :
    phaseAction theta w=![w 0,Real.cos theta*w 1-Real.sin theta*w 2,
      Real.sin theta*w 1+Real.cos theta*w 2] := by
  have hc:=Real.cos_two_mul (theta/2)
  have hs:=Real.sin_two_mul (theta/2)
  have hu:=Real.sin_sq_add_cos_sq (theta/2)
  have ht:2*(theta/2)=theta:=by ring
  rw [ht] at hc hs
  ext i
  fin_cases i <;>
    simp [phaseAction,action,dot,bracket,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply]
  · nlinarith [congrArg (fun z:ℝ=>z*w 0) hu]
  · rw [hc,hs]; nlinarith [congrArg (fun z:ℝ=>z*w 1) hu]
  · rw [hc,hs]; nlinarith [congrArg (fun z:ℝ=>z*w 2) hu]

/-- A varying actual gauge detects the sign of the inhomogeneous term.
Changing minus dk*k-inverse to plus gives the opposite nonzero connection. -/
theorem nonconstant_gauge_sign (t:ℝ) :
    let k:=fun x=>axisCurve (-x);
    -(deriv k t*(k t).conjTranspose)=matrix axis ∧
    deriv k t*(k t).conjTranspose≠matrix axis := by
  dsimp only
  have hd:=phase_derivative (fun x:ℝ=>-x) t (-1) (hasDerivAt_id t).neg
  have hi:axisCurve (-t)*(axisCurve (-t)).conjTranspose=1:=
    Matrix.mul_eq_one_comm.mp (phase_unit (-t))
  have he:deriv (fun x=>axisCurve (-x)) t*(axisCurve (-t)).conjTranspose=
      -matrix axis := by
    rw [hd.deriv,Matrix.mul_assoc,hi,mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axis,matrix] <;> ring
  rw [he]
  constructor
  · simp
  · intro h
    have hm:=congrArg (fun M:Mat=>(M 0 0).im) h
    norm_num [axis,matrix] at hm


/-- No half-angle branch survives: the change of gauge depends only on
cos(phi), sin(phi), and the globally chosen quaternion frame lift. -/
theorem twist_phase_free (phi a:ℝ→ℝ) (v:ℝ→Vec) (t:ℝ) :
    twist phi a v t=spin (a t) (-phaseAction (phi t) (v t)) := by
  let h:=axisCurve (phi t)
  have hh:h*h.conjTranspose=1:=Matrix.mul_eq_one_comm.mp (phase_unit (phi t))
  have hc:h*matrix (-v t)*h.conjTranspose=
      matrix (-phaseAction (phi t) (v t)) := by
    change spin (Real.cos (phi t/2)) ![Real.sin (phi t/2),0,0] * matrix (-v t) *
      (spin (Real.cos (phi t/2)) ![Real.sin (phi t/2),0,0]).conjTranspose=_
    rw [spin_conjugation]
    apply congrArg matrix
    ext i
    fin_cases i <;> simp [phaseAction,action,dot,bracket,Matrix.vecHead,
      Matrix.vecTail,Pi.smul_apply] <;> ring
  change h*(spin (a t) (v t)).conjTranspose*h.conjTranspose=_
  rw [spin_conjTranspose,spin,mul_add,add_mul]
  simp only [mul_smul_comm,smul_mul_assoc,mul_one]
  rw [hh,hc]
  rfl

theorem twist_phase_periodic (phi a:ℝ→ℝ) (v:ℝ→Vec) (t:ℝ) :
    twist (fun x=>phi x+2*Real.pi) a v t=twist phi a v t := by
  rw [twist_phase_free,twist_phase_free,phase_action_formula,phase_action_formula]
  simp

end KWA4PhaseGauge
