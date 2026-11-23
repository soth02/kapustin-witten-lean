/-
Packet 054 -- regularity transport through the CONSTANT accepted052 projectors.

Each `project054 k` is a fixed real linear combination of at most two coordinates
with CONSTANT coefficients (`1`, `±1/2`).  Hence a projected coordinate of a
curve `w : ℝ → Fin 48 → ℝ` is differentiable wherever the coordinates of `w` are,
with derivative the SAME projector applied to the coordinate derivative `wd h` --
there is no extra `P' w` term, because `P` does not depend on `h`.  The controls in
`probes/ProjectorControls054.lean` exhibit the failure of this statement for an
`h`-dependent matrix, which is exactly the hypothesis being used here.
-/
import ProjectorAlgebra054

set_option autoImplicit false

namespace KWProjector054

open Set

variable {w wd : ℝ → Fin 48 → ℝ}

/-! ### Differentiability of one projected coordinate -/

theorem hasDerivAt_project054_zero {t : ℝ} (i : Fin 48)
    (hderiv : ∀ j : Fin 48, HasDerivAt (fun s => w s j) (wd t j) t) :
    HasDerivAt (fun s => project054 0 (w s) i) (project054 0 (wd t) i) t := by
  simp only [project054_zero]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]
    exact ((hderiv i).add ((hderiv (partner054 i)).const_mul (sgn054 i))).div_const 2
  · simp only [hp, Bool.false_eq_true, if_false]
    exact hasDerivAt_const t 0

theorem hasDerivAt_project054_one {t : ℝ} (i : Fin 48)
    (hderiv : ∀ j : Fin 48, HasDerivAt (fun s => w s j) (wd t j) t) :
    HasDerivAt (fun s => project054 1 (w s) i) (project054 1 (wd t) i) t := by
  simp only [project054_one]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]; exact hasDerivAt_const t 0
  · simp only [hp, Bool.false_eq_true, if_false]; exact hderiv i

theorem hasDerivAt_project054_two {t : ℝ} (i : Fin 48)
    (hderiv : ∀ j : Fin 48, HasDerivAt (fun s => w s j) (wd t j) t) :
    HasDerivAt (fun s => project054 2 (w s) i) (project054 2 (wd t) i) t := by
  simp only [project054_two]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]
    exact ((hderiv i).sub ((hderiv (partner054 i)).const_mul (sgn054 i))).div_const 2
  · simp only [hp, Bool.false_eq_true, if_false]
    exact hasDerivAt_const t 0

/-- Same curve, same derivative field, CONSTANT projector: `d/dt (P_k w) = P_k wd`. -/
theorem hasDerivAt_project054 {t : ℝ} (k : Fin 3) (i : Fin 48)
    (hderiv : ∀ j : Fin 48, HasDerivAt (fun s => w s j) (wd t j) t) :
    HasDerivAt (fun s => project054 k (w s) i) (project054 k (wd t) i) t := by
  fin_cases k
  · exact hasDerivAt_project054_zero i hderiv
  · exact hasDerivAt_project054_one i hderiv
  · exact hasDerivAt_project054_two i hderiv

/-! ### Continuity of one projected coordinate on a compact interval -/

theorem continuousOn_project054_zero {s : Set ℝ} (i : Fin 48)
    (hw : ∀ j : Fin 48, ContinuousOn (fun t => w t j) s) :
    ContinuousOn (fun t => project054 0 (w t) i) s := by
  simp only [project054_zero]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]
    exact (((hw i).add (continuousOn_const.mul (hw (partner054 i)))).div_const 2)
  · simp only [hp, Bool.false_eq_true, if_false]; exact continuousOn_const

theorem continuousOn_project054_one {s : Set ℝ} (i : Fin 48)
    (hw : ∀ j : Fin 48, ContinuousOn (fun t => w t j) s) :
    ContinuousOn (fun t => project054 1 (w t) i) s := by
  simp only [project054_one]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]; exact continuousOn_const
  · simp only [hp, Bool.false_eq_true, if_false]; exact hw i

theorem continuousOn_project054_two {s : Set ℝ} (i : Fin 48)
    (hw : ∀ j : Fin 48, ContinuousOn (fun t => w t j) s) :
    ContinuousOn (fun t => project054 2 (w t) i) s := by
  simp only [project054_two]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]
    exact (((hw i).sub (continuousOn_const.mul (hw (partner054 i)))).div_const 2)
  · simp only [hp, Bool.false_eq_true, if_false]; exact continuousOn_const

theorem continuousOn_project054 {s : Set ℝ} (k : Fin 3) (i : Fin 48)
    (hw : ∀ j : Fin 48, ContinuousOn (fun t => w t j) s) :
    ContinuousOn (fun t => project054 k (w t) i) s := by
  fin_cases k
  · exact continuousOn_project054_zero i hw
  · exact continuousOn_project054_one i hw
  · exact continuousOn_project054_two i hw

end KWProjector054

#print axioms KWProjector054.hasDerivAt_project054
#print axioms KWProjector054.continuousOn_project054
