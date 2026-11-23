import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace KerRealE1Clifford922

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
noncomputable def Ax : Mat := !![1,0,0,0; 0,-1,0,0; 0,0,0,-1; 0,0,-1,0]
noncomputable def Aw : Mat := !![0,1,0,0; 1,0,0,0; 0,0,-1,0; 0,0,0,1]
noncomputable def Ay : Mat := !![0,0,1,0; 0,0,0,-1; 0,1,0,0; 1,0,0,0]
noncomputable def A (j : Fin 3) : Mat := ![Ax,Aw,Ay] j

private theorem vec3_at_two {T : Type*} (a b c : T) :
    (![a,b,c] : Fin 3 → T) 2 = c := rfl
private theorem vec4_at_two {T : Type*} (a b c d : T) :
    (![a,b,c,d] : Fin 4 → T) 2 = c := rfl
private theorem vec4_at_three {T : Type*} (a b c d : T) :
    (![a,b,c,d] : Fin 4 → T) 3 = d := rfl

/-- The first literal diagonal case, checked before the universal tables. -/
theorem left_zero_zero :
    (A 0).transpose * A 0 + (A 0).transpose * A 0 = (2 : ℝ) • (1 : Mat) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    norm_num [A, Ax, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply]

private theorem left_row0 (j : Fin 3) :
    (A 0).transpose * A j + (A j).transpose * A 0 =
      if (0 : Fin 3) = j then (2 : ℝ) • (1 : Mat) else 0 := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [A, Ax, Aw, Ay, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      vec3_at_two, vec4_at_two, vec4_at_three, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

private theorem left_row1 (j : Fin 3) :
    (A 1).transpose * A j + (A j).transpose * A 1 =
      if (1 : Fin 3) = j then (2 : ℝ) • (1 : Mat) else 0 := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [A, Ax, Aw, Ay, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      vec3_at_two, vec4_at_two, vec4_at_three, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

private theorem left_row2 (j : Fin 3) :
    (A 2).transpose * A j + (A j).transpose * A 2 =
      if (2 : Fin 3) = j then (2 : ℝ) • (1 : Mat) else 0 := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [A, Ax, Aw, Ay, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      vec3_at_two, vec4_at_two, vec4_at_three, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

/-- The left Clifford table for the literal accepted920 coefficient matrices. -/
theorem clifford_left : ∀ i j : Fin 3,
    (A i).transpose * A j + (A j).transpose * A i =
      if i = j then (2 : ℝ) • (1 : Mat) else 0 := by
  intro i j
  fin_cases i
  · exact left_row0 j
  · exact left_row1 j
  · exact left_row2 j

private theorem right_row0 (j : Fin 3) :
    A 0 * (A j).transpose + A j * (A 0).transpose =
      if (0 : Fin 3) = j then (2 : ℝ) • (1 : Mat) else 0 := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num [A, Ax, Aw, Ay, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      vec3_at_two, vec4_at_two, vec4_at_three, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

private theorem right_row1 (j : Fin 3) :
    A 1 * (A j).transpose + A j * (A 1).transpose =
      if (1 : Fin 3) = j then (2 : ℝ) • (1 : Mat) else 0 := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num [A, Ax, Aw, Ay, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      vec3_at_two, vec4_at_two, vec4_at_three, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

private theorem right_row2 (j : Fin 3) :
    A 2 * (A j).transpose + A j * (A 2).transpose =
      if (2 : Fin 3) = j then (2 : ℝ) • (1 : Mat) else 0 := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num [A, Ax, Aw, Ay, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      vec3_at_two, vec4_at_two, vec4_at_three, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

/-- The right Clifford table, on the same matrices and with the same binders. -/
theorem clifford_right : ∀ i j : Fin 3,
    A i * (A j).transpose + A j * (A i).transpose =
      if i = j then (2 : ℝ) • (1 : Mat) else 0 := by
  intro i j
  fin_cases i
  · exact right_row0 j
  · exact right_row1 j
  · exact right_row2 j

end KerRealE1Clifford922
