import A4BodyAlgebra

noncomputable section
set_option maxHeartbeats 0
namespace KWA4BodyCurve
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve KWA4FrameExtraction KWA4BodyAlgebra
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem dot_hasDerivAt (v w : ℝ → Vec) (dv dw : Vec) (t : ℝ)
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun x => dot (v x) (w x)) (dot dv (w t)+dot (v t) dw) t := by
  have hv0 := hasDerivAt_pi.mp hv 0
  have hv1 := hasDerivAt_pi.mp hv 1
  have hv2 := hasDerivAt_pi.mp hv 2
  have hw0 := hasDerivAt_pi.mp hw 0
  have hw1 := hasDerivAt_pi.mp hw 1
  have hw2 := hasDerivAt_pi.mp hw 2
  convert ((hv0.mul hw0).add (hv1.mul hw1)).add (hv2.mul hw2) using 1
  simp [dot]
  ring

theorem bracket_hasDerivAt (v w : ℝ → Vec) (dv dw : Vec) (t : ℝ)
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun x => bracket (v x) (w x))
      (bracket dv (w t)+bracket (v t) dw) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hv0 := hasDerivAt_pi.mp hv 0
  have hv1 := hasDerivAt_pi.mp hv 1
  have hv2 := hasDerivAt_pi.mp hv 2
  have hw0 := hasDerivAt_pi.mp hw 0
  have hw1 := hasDerivAt_pi.mp hw 1
  have hw2 := hasDerivAt_pi.mp hw 2
  fin_cases i
  · convert (hv1.mul hw2).sub (hv2.mul hw1) using 1
    simp [bracket]
    ring
  · convert (hv2.mul hw0).sub (hv0.mul hw2) using 1
    simp [bracket]
    ring
  · convert (hv0.mul hw1).sub (hv1.mul hw0) using 1
    simp [bracket]
    ring

theorem action_hasDerivAt (a : ℝ → ℝ) (v : ℝ → Vec) (da : ℝ) (dv w : Vec) (t : ℝ)
    (ha : HasDerivAt a da t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun x => action (a x) (v x) w)
      (actionDerivative (a t) (v t) da dv w) t := by
  have hd := dot_hasDerivAt v v dv dv t hv hv
  have hdw := dot_hasDerivAt v (fun _ => w) dv 0 t hv (hasDerivAt_const t w)
  have hbw := bracket_hasDerivAt v (fun _ => w) dv 0 t hv (hasDerivAt_const t w)
  have h := ((((ha.pow 2).sub hd).smul_const w).add
    ((hdw.const_mul 2).smul hv)).add ((ha.const_mul 2).smul hbw)
  convert h using 1
  ext i
  fin_cases i <;> simp [actionDerivative,dot,bracket,Matrix.vecHead,Matrix.vecTail,
    Pi.smul_apply,Pi.add_apply] <;> ring

theorem actionMatrix_hasDerivAt (a : ℝ → ℝ) (v : ℝ → Vec) (da : ℝ) (dv : Vec) (t : ℝ)
    (ha : HasDerivAt a da t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun x => actionMatrix (a x) (v x))
      (actionMatrixDerivative (a t) (v t) da dv) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact hasDerivAt_pi.mp (action_hasDerivAt a v da dv (Pi.single j 1) t ha hv) i

/-- Genuine differentiated action identity. The quaternion norm and action
equalities hold along the curve; no body-rate equation is an input. -/
theorem curve_body_axial (a : ℝ → ℝ) (v : ℝ → Vec) (Q : ℝ → Rot)
    (da : ℝ) (dv : Vec) (t : ℝ) (ha : HasDerivAt a da t) (hv : HasDerivAt v dv t)
    (hu : ∀ x, (a x)^2+dot (v x) (v x)=1)
    (hQ : ∀ x, actionMatrix (a x) (v x)=Q x) :
    (spin (a t) (v t)).conjTranspose * deriv (fun x => spin (a x) (v x)) t =
      matrix ((1/2 : ℝ) • axial ((Q t).transpose * deriv Q t)) := by
  rw [actual_body_derivative a v t da dv ha hv hu]
  have hfun : Q = fun x => actionMatrix (a x) (v x) := funext (fun x => (hQ x).symm)
  have hder : deriv Q t = actionMatrixDerivative (a t) (v t) da dv := by
    rw [hfun]
    exact (actionMatrix_hasDerivAt a v da dv t ha hv).deriv
  rw [hder,← hQ t,← normalized_body_axial (a t) (v t) da dv (hu t)]

end KWA4BodyCurve
