import Residual512
set_option autoImplicit false
noncomputable section
namespace KWSmooth517
open KWCoordinateLaplacian MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff
variable {mu : Measure Point} [mu.IsAddHaarMeasure]

theorem convolution_fderiv (rho v : Point → ℝ)
    (hr : LocallyIntegrable rho mu) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) :
    fderiv ℝ (rho ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ), mu] v) =
      rho ⋆[((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).precompR (𝕜 := ℝ) Point, mu] fderiv ℝ v := by
  funext x
  exact (hc.hasFDerivAt_convolution_right ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) hr hv x).fderiv

theorem convolution_second_fderiv (rho v : Point → ℝ)
    (hr : LocallyIntegrable rho mu) (hv : ContDiff ℝ 2 v)
    (hc : HasCompactSupport v) :
    fderiv ℝ (fderiv ℝ (rho ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ), mu] v)) =
      MeasureTheory.convolution (𝕜 := ℝ) rho (fderiv ℝ (fderiv ℝ v))
        ((((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).precompR (𝕜 := ℝ) Point).precompR Point) mu := by
  rw [convolution_fderiv rho v hr (hv.of_le (by norm_num)) hc]
  funext x
  exact ((hc.fderiv ℝ).hasFDerivAt_convolution_right
    (((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).precompR (𝕜 := ℝ) Point) hr (hv.fderiv_right (by norm_num)) x).fderiv

theorem target_identity : KWMollify512.C2Approximation ↔
    (∀ (U K : Set Point) (v : Point → ℝ), IsOpen U → IsCompact K → K ⊆ U →
      ContDiffOn ℝ 2 v U → ∀ eta : ℝ, 0 < eta →
      ∃ w : Point → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) w ∧
        ∀ x ∈ K, ∀ j : ℕ, j ≤ 2 →
          ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j v x‖ ≤ eta) := Iff.rfl
end KWSmooth517