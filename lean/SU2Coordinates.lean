import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real coordinates for the frozen anti-Hermitian trace-zero matrix basis.
This is a representation bridge, not a field or existence theorem. -/
noncomputable section
namespace KWSU2Coordinates

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def bracket (v w : Vec) : Vec :=
  ![v 1*w 2-v 2*w 1, v 2*w 0-v 0*w 2, v 0*w 1-v 1*w 0]

def matrix (v : Vec) : Mat :=
  ![![-Complex.I*(v 0:ℂ)/2, (-(v 1:ℂ)+Complex.I*(v 2:ℂ))/2],
    ![((v 1:ℂ)+Complex.I*(v 2:ℂ))/2, Complex.I*(v 0:ℂ)/2]]

theorem matrix_zero : matrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem matrix_add (v w : Vec) : matrix (v+w) = matrix v+matrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring

theorem matrix_smul (a : ℝ) (v : Vec) : matrix (a • v) = (a:ℂ) • matrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring

theorem matrix_trace (v : Vec) : Matrix.trace (matrix v) = 0 := by
  simp [Matrix.trace, matrix, Fin.sum_univ_two]
  ring

theorem matrix_antiHermitian (v : Vec) : (matrix v).conjTranspose = -matrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, Matrix.conjTranspose_apply, map_div, map_add, map_mul] <;> ring

theorem matrix_bracket (v w : Vec) :
    matrix (bracket v w) = matrix v * matrix w - matrix w * matrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, bracket, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem matrix_injective : Function.Injective matrix := by
  intro v w h
  have h0 := congrArg (fun m : Mat => (m 0 0).im) h
  have h1 := congrArg (fun m : Mat => (m 1 0).re) h
  have h2 := congrArg (fun m : Mat => (m 1 0).im) h
  simp [matrix, Complex.div_ofNat_re, Complex.div_ofNat_im] at h0 h1 h2
  funext i
  fin_cases i <;> dsimp <;> linarith

theorem matrix_covers_su2 (m : Mat) (ha : m.conjTranspose = -m)
    (ht : Matrix.trace m = 0) : ∃ v : Vec, matrix v = m := by
  have h00 := congrArg (fun a : Mat => (a 0 0).re) ha
  have h01 := congrArg (fun a : Mat => a 0 1) ha
  have tr : m 0 0 + m 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have h11 : m 1 1 = -m 0 0 := eq_neg_of_add_eq_zero_right tr
  simp [Matrix.conjTranspose_apply] at h00 h01
  have hre : (m 0 0).re = 0 := by linarith
  refine ⟨![-2*(m 0 0).im, 2*(m 1 0).re, 2*(m 1 0).im], ?_⟩
  have he01 : m 0 1 = -star (m 1 0) := by
    change m 0 1 = -((starRingEnd ℂ) (m 1 0))
    simpa using (congrArg Neg.neg h01).symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, he01, h11, hre, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

end KWSU2Coordinates
