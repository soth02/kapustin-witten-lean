import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.LinearPMap

/-! Exact planner unit input2/004/L4. Mathlib-only; complex inner product is
conjugate-linear in its first slot. Time and both derivatives are real.
The partial operator is used only at the domain witnesses supplied by hdom.
No continuity, density, completeness, or self-adjointness is assumed for A. -/

set_option autoImplicit false
open scoped LinearPMap

namespace WZEnergy355

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem energy_deriv {A : E →ₗ.[ℂ] E}
    (hA : ∀ x y : A.domain,
      @Inner.inner ℂ E _ (A x) (y : E) = @Inner.inner ℂ E _ (x : E) (A y))
    {Γ Γ1 Γ2 : ℝ → E}
    (h1 : ∀ s, HasDerivAt Γ (Γ1 s) s)
    (h2 : ∀ s, HasDerivAt Γ1 (Γ2 s) s)
    (hdom : ∀ s, ∃ x y : A.domain,
      (x : E) = Γ s ∧ (y : E) = Γ1 s ∧ A x = Γ1 s ∧ A y = Γ2 s)
    (s : ℝ) :
    HasDerivAt (fun r => ‖Γ r‖ ^ 2)
      (2 * RCLike.re (@Inner.inner ℂ E _ (Γ s) (Γ1 s))) s ∧
    HasDerivAt (fun r => 2 * RCLike.re (@Inner.inner ℂ E _ (Γ r) (Γ1 r)))
      (4 * ‖Γ1 s‖ ^ 2) s := by
  have hn := (RCLike.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    ((h1 s).inner ℂ (h1 s))
  have hfirst : HasDerivAt (fun r => ‖Γ r‖ ^ 2)
      (2 * RCLike.re (@Inner.inner ℂ E _ (Γ s) (Γ1 s))) s := by
    convert hn using 1
    · funext r
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (Γ r)).symm
    · change 2 * RCLike.re (@Inner.inner ℂ E _ (Γ s) (Γ1 s)) =
        RCLike.re (@Inner.inner ℂ E _ (Γ s) (Γ1 s) +
          @Inner.inner ℂ E _ (Γ1 s) (Γ s))
      rw [map_add, inner_re_symm (𝕜 := ℂ) (Γ1 s) (Γ s)]
      ring
  obtain ⟨x, y, hx, hy, hAx, hAy⟩ := hdom s
  have hcross : @Inner.inner ℂ E _ (Γ s) (Γ2 s) =
      @Inner.inner ℂ E _ (Γ1 s) (Γ1 s) := by
    calc
      @Inner.inner ℂ E _ (Γ s) (Γ2 s) =
          @Inner.inner ℂ E _ (x : E) (A y) := by rw [hx, hAy]
      _ = @Inner.inner ℂ E _ (A x) (y : E) := (hA x y).symm
      _ = @Inner.inner ℂ E _ (Γ1 s) (Γ1 s) := by rw [hAx, hy]
  have hi := (RCLike.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    ((h1 s).inner ℂ (h2 s))
  refine ⟨hfirst, (hi.const_mul 2).congr_deriv ?_⟩
  change 2 * RCLike.re (@Inner.inner ℂ E _ (Γ s) (Γ2 s) +
    @Inner.inner ℂ E _ (Γ1 s) (Γ1 s)) = 4 * ‖Γ1 s‖ ^ 2
  rw [hcross, map_add, inner_self_eq_norm_sq]
  ring

end WZEnergy355
