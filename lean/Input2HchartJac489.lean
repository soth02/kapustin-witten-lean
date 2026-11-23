import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Matrix

namespace Input2HchartJac489

abbrev E := Fin 3 → ℝ
def box : Set E := {y | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi}
noncomputable def psi (y : E) : E :=
  ![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
    y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1]

noncomputable def mat (y : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := y 0; let b := y 1; let s := Real.sqrt (1-b^2)
  let c := Real.cos (y 2); let t := Real.sin (y 2)
  !![s*c, -r*b*c/s, -r*s*t; s*t, -r*b*t/s, r*s*c; b, r, 0]

noncomputable def jac (y : E) : E →L[ℝ] E := (Matrix.toLin' (mat y)).toContinuousLinearMap

theorem jac_apply (y v : E) : jac y v = mat y *ᵥ v := rfl

theorem derivative (y : E) (hb : y 1 ^ 2 < 1) : HasFDerivAt psi (jac y) y := by
  let p : Fin 3 → E →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hp (i : Fin 3) : HasFDerivAt (fun z : E => z i) (p i) y := hasFDerivAt_apply i y
  have hs0 : 0 < 1 - y 1 ^ 2 := sub_pos.mpr hb
  have hs : Real.sqrt (1-y 1^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs0)
  have hpow : HasFDerivAt (fun z : E => z 1 ^ 2) (y 1 • p 1 + y 1 • p 1) y := by
    simpa only [pow_two] using (hp 1).mul (hp 1)
  have hd := ((hasFDerivAt_const (1 : ℝ) y).sub hpow).sqrt (ne_of_gt hs0)
  have h0 := ((hp 0).mul hd).mul ((Real.hasDerivAt_cos (y 2)).comp_hasFDerivAt y (hp 2))
  have h1 := ((hp 0).mul hd).mul ((Real.hasDerivAt_sin (y 2)).comp_hasFDerivAt y (hp 2))
  have h2 := (hp 0).mul (hp 1)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  all_goals
    simp only [psi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · convert h0 using 1
    ext v
    simp [jac_apply, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p]
    <;> field_simp [hs]
    <;> ring
  · convert h1 using 1
    ext v
    simp [jac_apply, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p]
    <;> field_simp [hs]
    <;> ring
  · convert h2 using 1
    ext v
    simp [jac_apply, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p]
    <;> ring

theorem determinant (y : E) (hb : y 1 ^ 2 < 1) : (jac y).det = -(y 0 ^ 2) := by
  have hs0 : 0 < 1-y 1^2 := sub_pos.mpr hb
  have hs : Real.sqrt (1-y 1^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs0)
  have hsq := Real.sq_sqrt (le_of_lt hs0)
  have htr := Real.cos_sq_add_sin_sq (y 2)
  change LinearMap.det (Matrix.toLin' (mat y)) = _
  rw [LinearMap.det_toLin', Matrix.det_fin_three]
  let r := y 0
  let b := y 1
  let s := Real.sqrt (1-y 1^2)
  let c := Real.cos (y 2)
  let t := Real.sin (y 2)
  change (s*c)*(-r*b*t/s)*0 - (s*c)*(r*s*c)*r -
    (-r*b*c/s)*(s*t)*0 + (-r*b*c/s)*(r*s*c)*b +
    (-r*s*t)*(s*t)*r - (-r*s*t)*(-r*b*t/s)*b = _
  calc
    _ = -(y 0 ^ 2) * (Real.sqrt (1-y 1^2)^2 + y 1^2) *
        (Real.cos (y 2)^2 + Real.sin (y 2)^2) := by
          change (s*c)*(-r*b*t/s)*0 - (s*c)*(r*s*c)*r -
            (-r*b*c/s)*(s*t)*0 + (-r*b*c/s)*(r*s*c)*b +
            (-r*s*t)*(s*t)*r - (-r*s*t)*(-r*b*t/s)*b =
            -(r^2)*(s^2+b^2)*(c^2+t^2)
          have hsn : s ≠ 0 := hs
          field_simp only [hsn]
          <;> ring
    _ = -(y 0 ^ 2) := by rw [hsq, htr]; ring

theorem cone_chart_hasFDerivWithinAt_det :
    ∃ Ψ' : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)),
      ∀ y ∈ {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        HasFDerivWithinAt (fun y : Fin 3 → ℝ => ![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
            y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1]) (Ψ' y)
          {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi} y ∧
        |(Ψ' y).det| = y 0 ^ 2 := by
  refine ⟨jac, fun y hy => ⟨(derivative y hy.2.2.1).hasFDerivWithinAt, ?_⟩⟩
  rw [determinant y hy.2.2.1, abs_neg, abs_of_nonneg (sq_nonneg _)]

end Input2HchartJac489
