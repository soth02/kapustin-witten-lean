import A4BodyFrame

noncomputable section
set_option maxHeartbeats 0
namespace KWA4BodyWithin
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- Quaternion spin differentiation within an arbitrary set, including the
one-sided derivatives on a closed loop segment. -/
theorem spin_hasDerivWithinAt (a : ℝ → ℝ) (v : ℝ → Vec) (S : Set ℝ)
    (t da : ℝ) (dv : Vec) (ha : HasDerivWithinAt a da S t)
    (hv : HasDerivWithinAt v dv S t) :
    HasDerivWithinAt (fun x => spin (a x) (v x)) (spin da dv) S t := by
  have h0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mp hv 0)
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mp hv 1)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mp hv 2)
  have hA := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t ha
  simp only [Function.comp_def,Complex.ofRealCLM_apply] at h0 h1 h2 hA
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [spin,matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.one_apply,
      Complex.ofReal_ofNat,ite_true,ite_false,mul_one,mul_zero,add_zero,zero_add]
  · convert hA.sub (h0.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)
  · convert h1.neg.add (h2.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)
  · convert h1.add (h2.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)
  · convert hA.add (h0.const_mul Complex.I) using 1 <;> first | (funext x; simp; ring) | (simp; ring)

/-- Unit normalization supplies the tangent equation on an actual segment.
The unique-differential condition is explicit, so an isolated point cannot
silently force a derivative constraint. -/
theorem unit_tangent_within (a : ℝ → ℝ) (v : ℝ → Vec) (S : Set ℝ)
    (t da : ℝ) (dv : Vec) (ha : HasDerivWithinAt a da S t)
    (hv : HasDerivWithinAt v dv S t) (ht : t ∈ S)
    (hS : UniqueDiffWithinAt ℝ S t) (hu : ∀ x ∈ S, (a x)^2+dot (v x) (v x)=1) :
    a t*da+dot (v t) dv=0 := by
  have h0 := hasDerivWithinAt_pi.mp hv 0
  have h1 := hasDerivWithinAt_pi.mp hv 1
  have h2 := hasDerivWithinAt_pi.mp hv 2
  have h := (ha.pow 2).add (((h0.mul h0).add (h1.mul h1)).add (h2.mul h2))
  have hc := h.congr_of_mem (f₁ := fun _ => (1:ℝ))
    (fun x hx => (hu x hx).symm) ht
  have hz := hc.derivWithin hS
  rw [derivWithin_const] at hz
  simp [dot] at *
  nlinarith

end KWA4BodyWithin
