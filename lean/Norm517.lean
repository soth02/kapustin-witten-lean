/-
Copyright (c) 2022 Floris van Doorn. All rights reserved.
KW contributors modified this file. See ../notices/mathlib-LICENSE for the Apache 2.0 license and ../notices/README.md for the changes.
Authors: Floris van Doorn
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Normed bump function

In this file we define `KWSmooth517.normed f mu` to be the bump function `f` normalized so that
`∫ x, normed f mu x ∂mu = 1` and prove some properties of this function.
-/

noncomputable section

open Function Filter Set Metric MeasureTheory Module Measure
open scoped Topology

namespace KWSmooth517

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] {c : E} (f : ContDiffBump c) {x : E} {n : ℕ∞} {mu : Measure E}

/-- A bump function normed so that `∫ x, normed f mu x ∂mu = 1`. -/
noncomputable def normed (mu : Measure E) : E → ℝ := fun x => f x / ∫ x, f x ∂mu

theorem normed_def {mu : Measure E} (x : E) : normed f mu x = f x / ∫ x, f x ∂mu :=
  rfl

theorem nonneg_normed (x : E) : 0 ≤ normed f mu x :=
  div_nonneg f.nonneg <| integral_nonneg f.nonneg'

theorem contDiff_normed {n : ℕ∞} : ContDiff ℝ n (normed f mu) :=
  f.contDiff.div_const _

theorem continuous_normed : Continuous (normed f mu) :=
  f.continuous.div_const _

theorem normed_sub (x : E) : normed f mu (c - x) = normed f mu (c + x) := by
  simp_rw [normed_def f, f.sub]

theorem normed_neg (f : ContDiffBump (0 : E)) (x : E) : normed f mu (-x) = normed f mu x := by
  simp_rw [normed_def f, f.neg]

variable [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure mu]

theorem integrable : Integrable f mu :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

theorem integrable_normed : Integrable (normed f mu) mu :=
  (integrable f).div_const _

section
variable [mu.IsOpenPosMeasure]

theorem integral_pos : 0 < ∫ x, f x ∂mu := by
  refine (integral_pos_iff_support_of_nonneg f.nonneg' (integrable f)).mpr ?_
  rw [f.support_eq]
  exact measure_ball_pos mu c f.rOut_pos

theorem integral_normed : ∫ x, normed f mu x ∂mu = 1 := by
  simp_rw [KWSmooth517.normed, div_eq_mul_inv, mul_comm (f _), ← smul_eq_mul, integral_smul]
  exact inv_mul_cancel₀ (integral_pos f).ne'

theorem support_normed_eq : Function.support (normed f mu) = Metric.ball c f.rOut := by
  unfold KWSmooth517.normed
  rw [support_div, f.support_eq, support_const (integral_pos f).ne', inter_univ]

theorem tsupport_normed_eq : tsupport (normed f mu) = Metric.closedBall c f.rOut := by
  rw [tsupport, (support_normed_eq f), closure_ball _ f.rOut_pos.ne']

theorem hasCompactSupport_normed : HasCompactSupport (normed f mu) := by
  simp only [HasCompactSupport, tsupport_normed_eq (mu := mu) f, isCompact_closedBall]


end
end KWSmooth517
