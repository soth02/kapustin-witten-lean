import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A smooth bijection with invertible actual derivatives has a smooth global
inverse. Inverse continuity and inverse smoothness are conclusions, not inputs.
The proof identifies the global inverse locally with the inverse supplied by
the inverse function theorem. -/
noncomputable section
namespace KWSmoothGlobalInverse
open Filter
open scoped Topology ContDiff

/-- The actual `Function.invFun` is smooth when the forward map is a smooth
bijection and its derivative at every point is a continuous linear equivalence.
No continuity or regularity condition is imposed on the inverse. -/
theorem contDiff_invFun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hbij : Function.Bijective F)
    (hderiv : ∀ a, ∃ e : E ≃L[ℝ] E,
      fderiv ℝ F a = e.toContinuousLinearMap) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Function.invFun F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro b
  obtain ⟨a, rfl⟩ := hbij.surjective b
  obtain ⟨e, he⟩ := hderiv a
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hFa : ContDiffAt ℝ (∞ : WithTop ℕ∞) F a := hF.contDiffAt
  have hDa : HasFDerivAt F e.toContinuousLinearMap a := by
    rw [← he]
    exact (hF.differentiable hn a).hasFDerivAt
  have hleft : ∀ᶠ x in 𝓝 a, Function.invFun F (F x) = x :=
    Filter.Eventually.of_forall (Function.leftInverse_invFun hbij.injective)
  have heq : Function.invFun F =ᶠ[𝓝 (F a)] hFa.localInverse hDa hn :=
    (hFa.hasStrictFDerivAt' hDa hn).localInverse_unique hleft
  exact (hFa.to_localInverse hDa hn).congr_of_eventuallyEq heq

end KWSmoothGlobalInverse
