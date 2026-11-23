import Mathlib.Analysis.SpecialFunctions.SmoothTransition
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace KerRealPoissonProfile1050

/-- The fixed P01 profile of Written1045 Lemma 1.1: `t ↦ smoothTransition (2 - 2 t)`. -/
noncomputable def profile1045 (t : ℝ) : ℝ := Real.smoothTransition (2 - 2 * t)

theorem profile1045_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) profile1045 :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem profile1045_bounds (t : ℝ) : 0 ≤ profile1045 t ∧ profile1045 t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem profile1045_zero : profile1045 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

theorem profile1045_half : profile1045 (1 / 2) = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

theorem profile1045_one : profile1045 1 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

theorem profile1045_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : profile1045 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem profile1045_guards :
    ContDiff ℝ (∞ : WithTop ℕ∞) profile1045 ∧
      (∀ t : ℝ, 0 ≤ profile1045 t ∧ profile1045 t ≤ 1) ∧
      0 < profile1045 0 ∧
      (∀ t : ℝ, 1 ≤ t → profile1045 t = 0) :=
  ⟨profile1045_contDiff, profile1045_bounds,
    by rw [profile1045_zero]; exact one_pos,
    fun _ ht => profile1045_eq_zero_of_one_le ht⟩

end KerRealPoissonProfile1050
