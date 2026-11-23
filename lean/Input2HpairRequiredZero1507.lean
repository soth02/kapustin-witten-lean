import Input2HpairExtend502
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Input2HpairRequiredZero1507
abbrev E := EuclideanSpace ℂ (Fin 8 × Fin 3)

-- Unconditional joint witness for every retained hI clause.
theorem zero_fixture :
    ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 → ∀ φ : E,
        (∫ b : ℝ, ⟪(deriv ξ b) • (0 : E) + ξ b • (0 : E), (0 : E)⟫_ℂ) =
        ∫ b : ℝ, ⟪ξ b • φ, (0 : ℂ) • (0 : E)⟫_ℂ := by
  apply Input2HpairExtend502.hpair_of_separated
    (fun _ => (0 : E →L[ℝ] E)) (fun _ => (0 : E →L[ℝ] E)) 0 (fun _ => 0)
  intro ξ τ δ hξ hξc hξs hδ hmargin hτ hτ0 hτ1 φ
  simp

end Input2HpairRequiredZero1507
