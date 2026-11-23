import CollarGlue1417
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
namespace CollarInterface1417
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem projected_constant_nonneg (P : E →L[ℝ] E) {G : ℝ} (hG : 0 ≤ G) :
    0 ≤ ‖P‖ * G := mul_nonneg (norm_nonneg P) hG

/-- The negative-branch integral bound is independent of the sign of the eigenvalue.
The nonnegative forcing constant needed by both branch interfaces is exported explicitly. -/
theorem branch_data (P α : E →L[ℝ] E) {lam δ G M : ℝ} {v g : ℝ → E}
    (hP : ∀ x, P (α x) = lam • P x)
    (hv : ∀ b ∈ Ioc 0 δ, HasDerivAt v ((1 / b) • α (v b) + g b) b)
    (hg : ContinuousOn g (Ioc 0 δ)) (hG0 : 0 ≤ G)
    (hG : ∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖g s‖ ^ 2) ≤ G ^ 2)
    (hM : ∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖v s‖ ^ 2) ≤ M) :
    (∀ b ∈ Ioc 0 δ, HasDerivAt (fun s => P (v s))
      ((lam / b) • P (v b) + P (g b)) b) ∧
    ContinuousOn (fun s => P (g s)) (Ioc 0 δ) ∧
    (∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖P (g s)‖ ^ 2) ≤ (‖P‖ * G) ^ 2) ∧
    (∀ a ∈ Ioc 0 δ, (∫ s in a..δ, ‖P (v s)‖ ^ 2) ≤ ‖P‖ ^ 2 * M) ∧
    0 ≤ ‖P‖ * G := by
  obtain ⟨hd, hc, hq, hm⟩ := CollarGlue1417.branch_equation P α hP hv hg hG hM
  exact ⟨hd, hc, hq, hm, projected_constant_nonneg P hG0⟩
end CollarInterface1417
