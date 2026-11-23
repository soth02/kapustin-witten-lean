import MWLitSpModeHalfLineExistence849
set_option autoImplicit false
noncomputable section
namespace ControlsMW849
open Set Filter MeasureTheory
open scoped Topology
open MWLitSpModeContract784

/-! ## T1. Exact existence importer and complete `halfLine_existsUnique` consumer -/

theorem halfLine_exists_import (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (g : ℝ → ModeState) (hga : ModeAdmissible n g) (hg : ContinuousOn g (Ici T))
    (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B) (a : ModeState) (ha : a ∈ EPlusSpace n) :
    ∃ u : BoundedContinuousFunction (Ici T) ModeState,
      IsHalfLineSolution n T g (extendIci T u) a :=
  MWLitSpModeHalfLineExistence849.halfLine_exists n T hT hSmall g hga hg hgb a ha

/-- Complete M3 half-line existence and uniqueness theorem (784 `halfLine_existsUnique` signature),
proved by combining `MWLitSpModeHalfLineExistence849.halfLine_exists` with
`MWLitSpModeHalfLineLean797.halfLine_unique`, without referencing the sorry'd 784 theorem. -/
theorem halfLine_existsUnique (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (g : ℝ → ModeState) (hga : ModeAdmissible n g) (hg : ContinuousOn g (Ici T))
    (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B) (a : ModeState) (ha : a ∈ EPlusSpace n) :
    ∃! u : BoundedContinuousFunction (Ici T) ModeState,
      IsHalfLineSolution n T g (extendIci T u) a := by
  obtain ⟨u, hu⟩ :=
    MWLitSpModeHalfLineExistence849.halfLine_exists n T hT hSmall g hga hg hgb a ha
  refine ⟨u, hu, fun v hv => ?_⟩
  exact (MWLitSpModeHalfLineLean797.halfLine_unique n T hSmall g hg hgb a u v hu hv).symm

/-! ## T2. Negative-`T` (`T = -log(7/2)`) nonzero-forcing existence and uniqueness control -/

/-- Nonzero constant cosine-slot forcing `g(t) = (1, 0)` on `ModeState`. -/
noncomputable def gCosConst : ℝ → ModeState :=
  fun _ s _ => if s = 0 then 1 else 0

theorem gCosConst_ne_zero : gCosConst 0 ≠ 0 := by
  intro h
  have h0 : gCosConst 0 0 0 = 0 := by rw [h]; rfl
  simp [gCosConst] at h0

theorem gCosConst_admissible : ModeAdmissible 0 gCosConst := by
  intro _ y
  funext i
  simp [gCosConst]

theorem norm_gCosConst_le (t : ℝ) : ‖gCosConst t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun s => ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  fin_cases s <;> simp [gCosConst]

theorem hSmall_zero (T : ℝ) : 10 * Real.exp (-T) * ‖Hmode 0‖ < (1 / 2 : ℝ) := by
  have hH : Hmode 0 = 0 := ContinuousLinearMap.ext MWLitSpModeHalfLineLean797.Hmode_zero_apply
  rw [hH, norm_zero, mul_zero]
  norm_num

theorem negT_nonzero_forcing_exists :
    ∃ u : BoundedContinuousFunction (Ici (-Real.log (7 / 2))) ModeState,
      IsHalfLineSolution 0 (-Real.log (7 / 2)) gCosConst
        (extendIci (-Real.log (7 / 2)) u) 0 :=
  MWLitSpModeHalfLineExistence849.halfLine_exists 0 (-Real.log (7 / 2))
    MWLitSpModeHalfLineLean797.negT_allowed.1 (hSmall_zero (-Real.log (7 / 2)))
    gCosConst gCosConst_admissible continuousOn_const
    ⟨1, fun t _ => norm_gCosConst_le t⟩ 0 (Submodule.zero_mem (EPlusSpace 0))

theorem negT_nonzero_forcing_existsUnique :
    ∃! u : BoundedContinuousFunction (Ici (-Real.log (7 / 2))) ModeState,
      IsHalfLineSolution 0 (-Real.log (7 / 2)) gCosConst
        (extendIci (-Real.log (7 / 2)) u) 0 :=
  halfLine_existsUnique 0 (-Real.log (7 / 2))
    MWLitSpModeHalfLineLean797.negT_allowed.1 (hSmall_zero (-Real.log (7 / 2)))
    gCosConst gCosConst_admissible continuousOn_const
    ⟨1, fun t _ => norm_gCosConst_le t⟩ 0 (Submodule.zero_mem (EPlusSpace 0))

/-! ## T3. Primitive-bound sign-discipline check at the reviewed negative-time R1 data -/

noncomputable def T_r1 : ℝ := -Real.log (7 / 2)
noncomputable def s_r1 : ℝ := -Real.log 3
noncomputable def t_r1 : ℝ := -Real.log 2

theorem r1_order : T_r1 < s_r1 ∧ s_r1 < t_r1 ∧ t_r1 < 0 := by
  unfold T_r1 s_r1 t_r1
  have h1 : Real.log 3 < Real.log (7 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem exp_neg_T_r1 : Real.exp (-T_r1) = 7 / 2 := by
  unfold T_r1
  rw [neg_neg, Real.exp_log (by norm_num)]

theorem exp_s_r1 : Real.exp s_r1 = 1 / 3 := by
  unfold s_r1
  rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem exp_two_s_r1 : Real.exp (2 * s_r1) = 1 / 9 := by
  have h : 2 * s_r1 = s_r1 + s_r1 := by ring
  rw [h, Real.exp_add, exp_s_r1]
  norm_num

theorem exp_neg_s_r1 : Real.exp (-s_r1) = 3 := by
  unfold s_r1
  rw [neg_neg, Real.exp_log (by norm_num)]

theorem exp_neg_two_s_r1 : Real.exp (-2 * s_r1) = 9 := by
  have h : -2 * s_r1 = -s_r1 + -s_r1 := by ring
  rw [h, Real.exp_add, exp_neg_s_r1]
  norm_num

theorem exp_t_r1 : Real.exp t_r1 = 1 / 2 := by
  unfold t_r1
  rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem exp_two_t_r1 : Real.exp (2 * t_r1) = 1 / 4 := by
  have h : 2 * t_r1 = t_r1 + t_r1 := by ring
  rw [h, Real.exp_add, exp_t_r1]
  norm_num

/-- At the negative-time R1 counterexample `(T, s, t) = (-log(7/2), -log 3, -log 2)`, the old
795 domination inequalities `e^s ≤ e^{2t}` (`1/3 ≤ 1/4`) and `e^{-2s} ≤ e^{-s}` (`9 ≤ 3`) are false. -/
theorem r1_old_bounds_false :
    ¬ ((1 / 3 : ℝ) ≤ 1 / 4) ∧
    ¬ ((9 : ℝ) ≤ 3) ∧
    ¬ (Real.exp s_r1 ≤ Real.exp (2 * t_r1)) ∧
    ¬ (Real.exp (-2 * s_r1) ≤ Real.exp (-s_r1)) := by
  rw [exp_s_r1, exp_two_t_r1, exp_neg_two_s_r1, exp_neg_s_r1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- At the same negative-time R1 data, the corrected replacement bounds `e^s ≤ e^t`,
`e^{2s} ≤ e^{2t}`, and `e^{-2s} ≤ e^{-T} e^{-s}` hold. -/
theorem r1_corrected_bounds_true :
    Real.exp s_r1 ≤ Real.exp t_r1 ∧
    Real.exp (2 * s_r1) ≤ Real.exp (2 * t_r1) ∧
    Real.exp (-2 * s_r1) ≤ Real.exp (-T_r1) * Real.exp (-s_r1) := by
  rw [exp_s_r1, exp_t_r1, exp_two_s_r1, exp_two_t_r1,
    exp_neg_two_s_r1, exp_neg_T_r1, exp_neg_s_r1]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end ControlsMW849

#print axioms ControlsMW849.halfLine_exists_import
#print axioms ControlsMW849.halfLine_existsUnique
#print axioms ControlsMW849.negT_nonzero_forcing_exists
#print axioms ControlsMW849.negT_nonzero_forcing_existsUnique
#print axioms ControlsMW849.r1_old_bounds_false
#print axioms ControlsMW849.r1_corrected_bounds_true

