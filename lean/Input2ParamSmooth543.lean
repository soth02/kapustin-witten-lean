import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Input2ParamSmooth543

/-- One differentiation step: for a jointly `C^∞` integrand, the parametric interval
integral has derivative at every point given by the parametric interval integral of the
partial derivative `(fderiv ℝ g (s, y)).comp (inr ℝ ℝ E)`. -/
theorem hasFDerivAt_intervalIntegral_param {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : ℝ × E → F) (hg : ContDiff ℝ ∞ g) (a b : ℝ) (y₀ : E) :
    HasFDerivAt (fun y : E => ∫ s in a..b, g (s, y))
      (∫ s in a..b, (fderiv ℝ g (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ := by
  have hgc : Continuous g := hg.continuous
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hg'c : Continuous fun p : ℝ × E => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    ((contDiff_infty_iff_fderiv.1 hg).2.continuous).clm_comp continuous_const
  have hK : IsCompact (Set.uIcc a b ×ˢ Metric.closedBall y₀ 1) :=
    isCompact_uIcc.prod (isCompact_closedBall y₀ 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg'c.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => g (s, y))
    (F' := fun y s => (fderiv ℝ g (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E))
    (bound := fun _ => C) (ε := 1) one_pos ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall (fun y => ?_)
    exact (hgc.comp (Continuous.prodMk_left y)).aestronglyMeasurable
  · exact (hgc.comp (Continuous.prodMk_left y₀)).intervalIntegrable a b
  · exact (hg'c.comp (Continuous.prodMk_left y₀)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ht y hy => ?_)
    exact hC (t, y) ⟨Set.uIoc_subset_uIcc ht, Metric.ball_subset_closedBall hy⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun t _ y _ => ?_)
    exact (hgd (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)

/-- Finite-order statement, by induction on the order, generalizing the codomain:
the derivative of a parametric integral is again a parametric integral, valued in
the complete space `E →L[ℝ] F`. -/
theorem contDiff_nat_intervalIntegral_param {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (g : ℝ × E → F), ContDiff ℝ ∞ g → ∀ a b : ℝ,
      ContDiff ℝ n (fun y : E => ∫ s in a..b, g (s, y)) := by
  induction n with
  | zero =>
    intro F _ _ _ g hg a b
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y s => g (s, y)) (hg.continuous.comp continuous_swap) a b
  | succ n ih =>
    intro F _ _ _ g hg a b
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun y => ∫ s in a..b,
      (fderiv ℝ g (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E), ?_, fun y => ?_⟩
    · exact ih (fun p : ℝ × E => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E))
        ((contDiff_infty_iff_fderiv.1 hg).2.clm_comp contDiff_const) a b
    · exact hasFDerivAt_intervalIntegral_param g hg a b y

theorem contDiff_intervalIntegral_param {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : ℝ × E → F) (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    ContDiff ℝ ∞ (fun y : E => ∫ s in a..b, g (s, y)) :=
  contDiff_infty.2 fun n => contDiff_nat_intervalIntegral_param n g hg a b

end Input2ParamSmooth543
