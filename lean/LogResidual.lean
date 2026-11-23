import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual local second derivatives of a logarithm. The neighborhood derivative
hypothesis is essential: pointwise first-derivative data alone do not justify
differentiating `deriv`. Physical coordinate instantiation is separate. -/

noncomputable section

namespace KWLogResidual

open scoped Topology

theorem hasDerivAt_deriv_log (f g : ℝ → ℝ) (x g' : ℝ)
    (hlocal : ∀ᶠ u in 𝓝 x, HasDerivAt f (g u) u ∧ f u ≠ 0)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (deriv (fun u => Real.log (f u)))
      ((g' * f x - (g x)^2) / (f x)^2) x := by
  have hx := hlocal.self_of_nhds
  have heq : deriv (fun u => Real.log (f u)) =ᶠ[𝓝 x]
      (fun u => g u / f u) :=
    hlocal.mono (fun u hu => (hu.1.log hu.2).deriv)
  have hd := hg.div hx.1 hx.2
  have hd' : HasDerivAt (fun u => g u / f u)
      ((g' * f x - (g x)^2) / (f x)^2) x := by
    simpa only [pow_two] using hd
  exact hd'.congr_of_eventuallyEq heq

theorem deriv_deriv_log (f g : ℝ → ℝ) (x g' : ℝ)
    (hlocal : ∀ᶠ u in 𝓝 x, HasDerivAt f (g u) u ∧ f u ≠ 0)
    (hg : HasDerivAt g g' x) :
    deriv (deriv (fun u => Real.log (f u))) x =
      (g' * f x - (g x)^2) / (f x)^2 :=
  (hasDerivAt_deriv_log f g x g' hlocal hg).deriv

/-- Three coordinate slices through the same nonzero value. This is an actual
sum of iterated derivatives, not a PDE or a claimed physical residual. -/
theorem log_laplacian_residual
    (f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ) (x₁ x₂ x₃ d₁ d₂ d₃ v p : ℝ)
    (h₁ : ∀ᶠ u in 𝓝 x₁, HasDerivAt f₁ (g₁ u) u ∧ f₁ u ≠ 0)
    (h₂ : ∀ᶠ u in 𝓝 x₂, HasDerivAt f₂ (g₂ u) u ∧ f₂ u ≠ 0)
    (h₃ : ∀ᶠ u in 𝓝 x₃, HasDerivAt f₃ (g₃ u) u ∧ f₃ u ≠ 0)
    (hd₁ : HasDerivAt g₁ d₁ x₁) (hd₂ : HasDerivAt g₂ d₂ x₂)
    (hd₃ : HasDerivAt g₃ d₃ x₃)
    (hv₁ : f₁ x₁ = v) (hv₂ : f₂ x₂ = v) (hv₃ : f₃ x₃ = v) :
    v^2 * (deriv (deriv (fun u => Real.log (f₁ u))) x₁ +
      deriv (deriv (fun u => Real.log (f₂ u))) x₂ +
      deriv (deriv (fun u => Real.log (f₃ u))) x₃ + p / v^2) =
    v * (d₁ + d₂ + d₃) - ((g₁ x₁)^2 + (g₂ x₂)^2 + (g₃ x₃)^2) + p := by
  have hv : v ≠ 0 := by simpa only [hv₁] using h₁.self_of_nhds.2
  rw [deriv_deriv_log f₁ g₁ x₁ d₁ h₁ hd₁,
    deriv_deriv_log f₂ g₂ x₂ d₂ h₂ hd₂,
    deriv_deriv_log f₃ g₃ x₃ d₃ h₃ hd₃, hv₁, hv₂, hv₃]
  field_simp
  ring

#print axioms hasDerivAt_deriv_log
#print axioms deriv_deriv_log
#print axioms log_laplacian_residual

/-- The exponential term in the scalar equation for a positive amplitude. -/
theorem exp_neg_two_log (v : ℝ) (hv : 0 < v) :
    Real.exp (-2 * Real.log v) = 1 / v^2 := by
  rw [show -2 * Real.log v = -(Real.log v + Real.log v) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log hv]
  simp [pow_two, one_div]

end KWLogResidual
