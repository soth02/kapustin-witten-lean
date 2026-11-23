import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Input2QuarticProjections400

noncomputable def cubic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E →L[ℝ] E) (a b c d : ℝ) : E →L[ℝ] E :=
  a • α.comp (α.comp α) + b • α.comp α + c • α + d • ContinuousLinearMap.id ℝ E

theorem cubic_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E →L[ℝ] E) (a b c d : ℝ) (x : E) :
    cubic α a b c d x = a • α (α (α x)) + b • α (α x) + c • α x + d • x := by
  simp [cubic]

noncomputable def projections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E →L[ℝ] E) : Fin 4 → (E →L[ℝ] E) :=
  ![cubic α (1/12) (1/6) (-1/12) (-1/6),
    cubic α (-1/6) (-1/6) (2/3) (2/3),
    cubic α (1/6) (-1/6) (-2/3) (2/3),
    cubic α (-1/12) (1/6) (1/12) (-1/6)]

theorem cubic_commutes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E →L[ℝ] E) (a b c d : ℝ) (x : E) :
    cubic α a b c d (α x) = α (cubic α a b c d x) := by
  simp only [cubic_apply, map_add, map_smul]

theorem projections_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E →L[ℝ] E)
    (hα : ∀ x : E, α (α (α (α x))) - (5 : ℝ) • α (α x) + (4 : ℝ) • x = 0)
    (i : Fin 4) (x : E) :
    projections α i (α x) = (![2, 1, -1, -2] : Fin 4 → ℝ) i • projections α i x := by
  have hx : α (α (α (α x))) = (5 : ℝ) • α (α x) - (4 : ℝ) • x := by
    calc
      _ = (α (α (α (α x))) - (5 : ℝ) • α (α x) + (4 : ℝ) • x) +
          (5 : ℝ) • α (α x) - (4 : ℝ) • x := by module
      _ = _ := by rw [hα x]; module
  fin_cases i <;> norm_num [projections, cubic_apply] <;> rw [hx] <;> module

theorem projections_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E →L[ℝ] E) (x : E) : ∑ i : Fin 4, projections α i x = x := by
  simp [Fin.sum_univ_succ, projections, cubic_apply]
  module

theorem quartic_spectral_projections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E →L[ℝ] E)
    (hα : ∀ x : E, α (α (α (α x))) - (5 : ℝ) • α (α x) + (4 : ℝ) • x = 0) :
    ∃ P : Fin 4 → (E →L[ℝ] E),
      (∀ (i : Fin 4) (x : E), P i (α x) = (![2, 1, -1, -2] : Fin 4 → ℝ) i • P i x) ∧
      (∀ (i : Fin 4) (x : E), α (P i x) = (![2, 1, -1, -2] : Fin 4 → ℝ) i • P i x) ∧
      (∀ x : E, ∑ i : Fin 4, P i x = x) := by
  refine ⟨projections α, projections_eigen α hα, ?_, projections_sum α⟩
  intro i x
  have hc : projections α i (α x) = α (projections α i x) := by
    fin_cases i <;> exact cubic_commutes α _ _ _ _ x
  exact hc.symm.trans (projections_eigen α hα i x)

end Input2QuarticProjections400
