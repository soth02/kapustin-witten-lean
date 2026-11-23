import SU2Coordinates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual frozen-basis quaternion matrices and their conjugation action.
No SO3 extraction or bent monodromy is assumed. -/
noncomputable section
set_option maxHeartbeats 0
namespace KWA4Quaternion
open KWSU2Coordinates

def dot (v w:Vec) : ℝ := v 0*w 0+v 1*w 1+v 2*w 2

def spin (a:ℝ) (v:Vec) : Mat := (a:ℂ) • (1:Mat)+(2:ℝ) • matrix v

def action (a:ℝ) (v w:Vec) : Vec :=
  (a^2-dot v v) • w + (2*dot v w) • v + (2*a) • bracket v w

private theorem scalar_mul (a b:ℝ) (v w:Vec) :
    spin a v * spin b w = spin (a*b-dot v w) (a • w+b • v+bracket v w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,dot,matrix,bracket,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem spin_conjTranspose (a:ℝ) (v:Vec) :
    (spin a v).conjTranspose=spin a (-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,matrix,Matrix.conjTranspose_apply,map_add,map_mul,map_div]

theorem spin_unitary (a:ℝ) (v:Vec) (hu:a^2+dot v v=1) :
    (spin a v).conjTranspose*spin a v=1 := by
  rw [spin_conjTranspose,scalar_mul]
  have h1:a*a-dot (-v) v=1 := by simp [dot] at *; nlinarith
  have h2:a • v+a • (-v)+bracket (-v) v=0 := by
    ext i
    fin_cases i <;> simp [bracket] <;> ring
  rw [h1,h2]
  simp [spin,matrix_zero]

theorem spin_det (a:ℝ) (v:Vec) :
    Matrix.det (spin a v)=(a^2+dot v v:ℝ) := by
  simp [Matrix.det_fin_two,spin,matrix,dot]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem spin_conjugation (a:ℝ) (v w:Vec) :
    spin a v * matrix w * (spin a v).conjTranspose=matrix (action a v w) := by
  rw [spin_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,action,dot,matrix,bracket,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

end KWA4Quaternion
