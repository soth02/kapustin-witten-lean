import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false

namespace Input2B2Calculus575

/-! `Mathlib.Analysis.Calculus.Deriv.Add` is not in the import closure of the frozen statement's
imports, so `HasDerivAt.add/neg/const_sub` are unavailable; these local helpers route through the
`HasFDerivAt` lemmas of `Mathlib.Analysis.Calculus.FDeriv.Add`, which is imported. -/

theorem hasDerivAt_add_aux {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun y => f y + g y) (f' + g') x :=
  (hf.hasFDerivAt.add hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

theorem hasDerivAt_neg_aux {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => -f y) (-f') x :=
  (hf.hasFDerivAt.neg).hasDerivAt.congr_deriv (by simp)

theorem hasDerivAt_const_sub_aux (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => c - f y) (-f') x :=
  (hf.hasFDerivAt.const_sub c).hasDerivAt.congr_deriv (by simp)

/-- On `(0,1)` the radicand `1 - t ^ 2` is positive. -/
theorem one_sub_sq_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  have h0 := ht.1
  have h1 := ht.2
  nlinarith

/-- On `(0,1)` the root `√(1 - t ^ 2)` is nonzero. -/
theorem sqrt_one_sub_sq_ne_zero {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - t ^ 2) ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (one_sub_sq_pos ht)

/-- Derivative of `t ↦ 1 / t` at a nonzero point. -/
theorem hasDerivAt_one_div {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / t) (-(b ^ 2)⁻¹) b := by
  simpa only [one_div] using hasDerivAt_inv hb

/-- Derivative of `t ↦ c * t + 1 / t`. -/
theorem hasDerivAt_lin_add_one_div (c : ℝ) {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ => c * t + 1 / t) (c - 1 / b ^ 2) b := by
  exact (hasDerivAt_add_aux ((hasDerivAt_id' b).const_mul c) (hasDerivAt_one_div hb)).congr_deriv
    (by ring)

/-- Derivative of `t ↦ √(1 - t ^ 2)` on `(0,1)`. -/
theorem hasDerivAt_sqrt_one_sub_sq {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-(b / Real.sqrt (1 - b ^ 2))) b := by
  have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * b)) b :=
    (hasDerivAt_const_sub_aux 1 (hasDerivAt_pow 2 b)).congr_deriv (by norm_num)
  have hne := sqrt_one_sub_sq_ne_zero hb
  exact (hq.sqrt (one_sub_sq_pos hb).ne').congr_deriv (by
    first
      | rw [neg_div, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      | (field_simp; ring)
      | field_simp)

/-- Continuity of `t ↦ √(1 - t ^ 2)` on all of `ℝ`. -/
theorem continuous_sqrt_one_sub_sq : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
  (continuous_const.sub (continuous_pow 2)).sqrt

/-- Continuity on `(0,1)` of `t ↦ c * t / √(1 - t ^ 2) + √(1 - t ^ 2) / t`. -/
theorem continuousOn_lin_div_sqrt_add (c : ℝ) :
    ContinuousOn (fun t : ℝ => c * t / Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - t ^ 2) / t)
      (Set.Ioo 0 1) := by
  apply ContinuousOn.add
  · exact ContinuousOn.div₀ ((continuous_const.mul continuous_id).continuousOn)
      continuous_sqrt_one_sub_sq.continuousOn (fun t ht => sqrt_one_sub_sq_ne_zero ht)
  · exact ContinuousOn.div₀ continuous_sqrt_one_sub_sq.continuousOn continuousOn_id
      (fun t ht => ht.1.ne')

/-- Continuity on `(0,1)` of `t ↦ c - 1 / t ^ 2`. -/
theorem continuousOn_const_sub_one_div_sq (c : ℝ) :
    ContinuousOn (fun t : ℝ => c - 1 / t ^ 2) (Set.Ioo 0 1) := by
  apply ContinuousOn.sub continuousOn_const
  exact ContinuousOn.div₀ continuousOn_const (continuous_pow 2).continuousOn
    (fun t ht => pow_ne_zero 2 ht.1.ne')

theorem b2_scalar_calculus (k : ℤ) :
    (∀ b ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ((k : ℝ) + 1) * t + 1 / t) ((k : ℝ) + 1 - 1 / b ^ 2) b ∧
      HasDerivAt (fun t : ℝ => ((k : ℝ) + 1 / 2) * Real.sqrt (1 - t ^ 2))
        (((k : ℝ) + 1 / 2) * (-(b / Real.sqrt (1 - b ^ 2)))) b ∧
      HasDerivAt (fun t : ℝ => -(((k : ℝ) + 2) * t + 1 / t)) (-((k : ℝ) + 2 - 1 / b ^ 2)) b) ∧
    ContinuousOn (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Set.Ioo 0 1) ∧
    ContinuousOn (fun t : ℝ => ((k : ℝ) + 2) * t / Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - t ^ 2) / t)
      (Set.Ioo 0 1) ∧
    ContinuousOn (fun t : ℝ => ((k : ℝ) + 3) * t / Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - t ^ 2) / t)
      (Set.Ioo 0 1) ∧
    ContinuousOn (fun t : ℝ => (k : ℝ) + 1 - 1 / t ^ 2) (Set.Ioo 0 1) ∧
    ContinuousOn (fun t : ℝ => (k : ℝ) + 2 - 1 / t ^ 2) (Set.Ioo 0 1) ∧
    ContinuousOn (fun t : ℝ => ((k : ℝ) + 1 / 2) * (-(t / Real.sqrt (1 - t ^ 2)))) (Set.Ioo 0 1) := by
  refine ⟨?_, continuous_sqrt_one_sub_sq.continuousOn, continuousOn_lin_div_sqrt_add _,
    continuousOn_lin_div_sqrt_add _, continuousOn_const_sub_one_div_sq _,
    continuousOn_const_sub_one_div_sq _, ?_⟩
  · intro b hb
    refine ⟨hasDerivAt_lin_add_one_div _ hb.1.ne',
      (hasDerivAt_sqrt_one_sub_sq hb).const_mul _, ?_⟩
    exact hasDerivAt_neg_aux (hasDerivAt_lin_add_one_div ((k : ℝ) + 2) hb.1.ne')
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.neg
    exact ContinuousOn.div₀ continuousOn_id continuous_sqrt_one_sub_sq.continuousOn
      (fun t ht => sqrt_one_sub_sq_ne_zero ht)

end Input2B2Calculus575
