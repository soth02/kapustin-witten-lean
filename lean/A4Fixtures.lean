import A4QuaternionCurve
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Exact extraction and derivative controls with nonidentity frames.
These are explicit fixtures, not arbitrary-SO3 reconstruction. -/
noncomputable section
namespace KWA4Fixtures
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

def scalarPart (Q:Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (1+Matrix.trace Q)/2

def vectorPart (Q:Matrix (Fin 3) (Fin 3) ℝ) : Vec :=
  ![(Q 2 1-Q 1 2)/(4*scalarPart Q),
    (Q 0 2-Q 2 0)/(4*scalarPart Q),
    (Q 1 0-Q 0 1)/(4*scalarPart Q)]

def testRotation : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1,0,0],![0,-7/25,-24/25],![0,24/25,-7/25]]

theorem extracted_nonidentity :
    scalarPart testRotation=3/5 ∧ vectorPart testRotation=![4/5,0,0] ∧
    ∀w:Vec, spin (scalarPart testRotation) (vectorPart testRotation)*matrix w*
      (spin (scalarPart testRotation) (vectorPart testRotation)).conjTranspose=
        matrix (testRotation.mulVec w) := by
  have hs:scalarPart testRotation=3/5 := by
    norm_num [scalarPart,testRotation,Matrix.trace,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    rw [show (36:ℝ)=6^2 by norm_num,show (25:ℝ)=5^2 by norm_num,Real.sqrt_sq (by norm_num),Real.sqrt_sq (by norm_num)]
    norm_num
  have hv:vectorPart testRotation=![4/5,0,0] := by
    rw [vectorPart]; norm_num only [hs]; norm_num [testRotation,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  refine ⟨hs,hv,?_⟩
  intro w
  rw [spin_conjugation,hs,hv]
  apply congrArg matrix
  ext i
  fin_cases i <;>
    simp [action,dot,bracket,testRotation,Matrix.mulVec,Fin.sum_univ_three,
      dotProduct,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply] <;> ring

def axisCurve (t:ℝ) : Mat := spin (Real.cos (t/2)) ![Real.sin (t/2),0,0]

theorem varying_axis_body (t:ℝ) :
    (axisCurve t).conjTranspose * deriv axisCurve t=matrix ![1,0,0] := by
  let a:ℝ→ℝ:=fun t=>Real.cos (t/2)
  let v:ℝ→Vec:=fun t=>![Real.sin (t/2),0,0]
  have ha:HasDerivAt a (-Real.sin (t/2)/2) t := by
    simpa [a,div_eq_mul_inv,neg_mul] using ((hasDerivAt_id t).div_const 2).cos
  have hv:HasDerivAt v ![Real.cos (t/2)/2,0,0] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [v] using ((hasDerivAt_id t).div_const 2).sin
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
  have hu:∀x,a x^2+dot (v x) (v x)=1 := by
    intro x
    simpa [a,v,dot,pow_two,add_comm] using Real.sin_sq_add_cos_sq (x/2)
  have h:=actual_body_derivative a v t _ _ ha hv hu
  change (axisCurve t).conjTranspose*deriv axisCurve t=_ at h
  rw [h]
  apply congrArg matrix
  ext i
  fin_cases i <;>
    simp [bodyRate,a,v,bracket,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]

end KWA4Fixtures
