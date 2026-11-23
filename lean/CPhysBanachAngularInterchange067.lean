import CPhysCartesianFourierInterchange065
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped ContDiff Matrix Interval
universe u

namespace CPhysBanachAngularInterchange067

private theorem partial_fderiv_continuous
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : KWCPhys363.Cartesian → ℝ → E)
    (hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K)) :
    Continuous (fun za : KWCPhys363.Cartesian × ℝ =>
      fderiv ℝ (fun z => K z za.2) za.1) := by
  have haux : ContDiff ℝ (∞ : WithTop ℕ∞)
      (Function.uncurry (fun za : KWCPhys363.Cartesian × ℝ =>
        fun z : KWCPhys363.Cartesian => K z za.2)) :=
    hK.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact Continuous.fderiv haux continuous_fst (by simp)

private theorem local_derivative_bound
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : KWCPhys363.Cartesian → ℝ → E)
    (hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K))
    (z0 : KWCPhys363.Cartesian) :
    ∃ B : ℝ, ∀ᵐ α ∂volume.restrict (Ι (0 : ℝ) (2 * Real.pi)),
      ∀ z ∈ ball z0 (1 : ℝ), ‖fderiv ℝ (fun x => K x α) z‖ ≤ B := by
  have hD := partial_fderiv_continuous K hK
  have hcompact : IsCompact (closedBall z0 (1 : ℝ) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall z0 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hD.continuousOn
  have hab : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine ⟨B, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with α hα
  intro z hz
  exact hB (z, α) ⟨ball_subset_closedBall hz,
    (uIcc_of_le hab) ▸ (uIoc_subset_uIcc hα)⟩

theorem smooth_kernel_integral_hasFDerivAt
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : KWCPhys363.Cartesian → ℝ → E)
    (hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K))
    (z0 : KWCPhys363.Cartesian) :
    HasFDerivAt (fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), K z α)
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fun z => K z α) z0) z0 := by
  have hfix (α : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => K z α) :=
    hK.comp (contDiff_id.prodMk contDiff_const)
  have hang (z : KWCPhys363.Cartesian) : Continuous (K z) :=
    (hK.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hD := partial_fderiv_continuous K hK
  obtain ⟨B, hbound⟩ := local_derivative_bound K hK z0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := K) (F' := fun z α => fderiv ℝ (fun x => K x α) z)
    (μ := volume) (bound := fun _ => B) (by norm_num : (0 : ℝ) < 1)
    (Eventually.of_forall fun z =>
      ((hang z).intervalIntegrable 0 (2 * Real.pi)).def'.aestronglyMeasurable)
    ((hang z0).intervalIntegrable 0 (2 * Real.pi))
    (((hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
      0 (2 * Real.pi)).def'.aestronglyMeasurable)
    hbound (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B)
      volume 0 (2 * Real.pi))
    (Eventually.of_forall fun α z _ =>
      ((hfix α).differentiable (by simp)).differentiableAt.hasFDerivAt)

end CPhysBanachAngularInterchange067
