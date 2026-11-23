import A4Quaternion
import StaticMonodromy

/-! Actual derivatives of unit quaternion curves in the frozen matrix basis.
The SO3-extraction and literal bent-frame instantiation are not assumed here. -/
noncomputable section
namespace KWA4QuaternionCurve
open KWSU2Coordinates KWA4Quaternion
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

def bodyRate (a:ℝ) (v:Vec) (da:ℝ) (dv:Vec) : Vec :=
  (2:ℝ) • (a • dv-da • v-bracket v dv)

theorem spin_hasDerivAt (a:ℝ→ℝ) (v:ℝ→Vec) (t da:ℝ) (dv:Vec)
    (ha:HasDerivAt a da t) (hv:HasDerivAt v dv t) :
    HasDerivAt (fun x=>spin (a x) (v x)) (spin da dv) t := by
  have h0 := (hasDerivAt_pi.mp hv 0).ofReal_comp
  have h1 := (hasDerivAt_pi.mp hv 1).ofReal_comp
  have h2 := (hasDerivAt_pi.mp hv 2).ofReal_comp
  have hA := ha.ofReal_comp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [spin,matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.one_apply,
      Complex.ofReal_ofNat,ite_true,ite_false,mul_one,mul_zero,add_zero,zero_add]
  · convert hA.sub (h0.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)
  · convert h1.neg.add (h2.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)
  · convert h1.add (h2.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)
  · convert hA.add (h0.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)

private theorem tangent (a:ℝ→ℝ) (v:ℝ→Vec) (t da:ℝ) (dv:Vec)
    (ha:HasDerivAt a da t) (hv:HasDerivAt v dv t)
    (hu:∀x,a x^2+dot (v x) (v x)=1) :
    a t*da+dot (v t) dv=0 := by
  have h0 := hasDerivAt_pi.mp hv 0
  have h1 := hasDerivAt_pi.mp hv 1
  have h2 := hasDerivAt_pi.mp hv 2
  have h := (ha.pow 2).add (((h0.mul h0).add (h1.mul h1)).add (h2.mul h2))
  have he : (fun x=>a x^2+(v x 0*v x 0+v x 1*v x 1+v x 2*v x 2))=
      (fun _:ℝ=>1) := by funext x; exact hu x
  rw [he] at h
  have hz := h.unique (hasDerivAt_const t (1:ℝ))
  simp [dot] at *
  nlinarith

theorem actual_body_derivative (a:ℝ→ℝ) (v:ℝ→Vec) (t da:ℝ) (dv:Vec)
    (ha:HasDerivAt a da t) (hv:HasDerivAt v dv t)
    (hu:∀x,a x^2+dot (v x) (v x)=1) :
    (spin (a t) (v t)).conjTranspose * deriv (fun x=>spin (a x) (v x)) t =
      matrix (bodyRate (a t) (v t) da dv) := by
  rw [(spin_hasDerivAt a v t da dv ha hv).deriv,spin_conjTranspose]
  have ht := tangent a v t da dv ha hv hu
  have hc : ((a t*da+dot (v t) dv:ℝ):ℂ)=0 := by exact_mod_cast ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,matrix,bodyRate,dot,bracket,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply] at * <;>
    ring_nf at * <;> simp [Complex.I_sq] at * <;> solve | ring | linear_combination hc

end KWA4QuaternionCurve
