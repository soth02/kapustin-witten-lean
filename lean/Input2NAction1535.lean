import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Input2NAction1535

/-- Finite pasting of measurable orbits; no measurable structure on the operator space. -/
theorem simple_action {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (mu : Measure ℝ) (N : ℝ → K →L[ℂ] K)
    (horbit : ∀ y : K, AEStronglyMeasurable (fun R => N R y) mu)
    (s : SimpleFunc ℝ K) : AEStronglyMeasurable (fun R => N R (s R)) mu := by
  classical
  induction s using SimpleFunc.induction' with
  | const c => exact horbit c
  | @pcw f g t ht hf hg =>
    have hp := AEStronglyMeasurable.piecewise ht hf.restrict hg.restrict
    convert hp using 1
    funext R
    by_cases hR : R ∈ t <;> simp [SimpleFunc.piecewise_apply, Set.piecewise, hR]

/-- The simple approximation converges after applying each continuous operator. -/
theorem approximation_action_tendsto {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : ℝ → K →L[ℂ] K) (v : ℝ → K) (hv : StronglyMeasurable v) (R : ℝ) :
    Tendsto (fun n => N R (hv.approx n R)) atTop (𝓝 (N R (v R))) :=
  ((N R).continuous.tendsto (v R)).comp (hv.tendsto_approx R)

theorem action_measurable {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (mu : Measure ℝ) (N : ℝ → K →L[ℂ] K) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ R ∂mu, ‖N R‖ ≤ C)
    (horbit : ∀ y : K, AEStronglyMeasurable (fun R => N R y) mu)
    (u : ℝ → K) (hu : AEStronglyMeasurable u mu) :
    AEStronglyMeasurable (fun R => N R (u R)) mu := by
  have hv := hu.stronglyMeasurable_mk
  have hs : ∀ n : ℕ, AEStronglyMeasurable
      (fun R => N R (hv.approx n R)) mu :=
    fun n => simple_action mu N horbit (hv.approx n)
  have hm : AEStronglyMeasurable (fun R => N R (hu.mk u R)) mu :=
    aestronglyMeasurable_of_tendsto_ae atTop hs
      (Filter.Eventually.of_forall (approximation_action_tendsto N (hu.mk u) hv))
  apply hm.congr
  filter_upwards [hu.ae_eq_mk] with R hR
  rw [hR]
end Input2NAction1535
