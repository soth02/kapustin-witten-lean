import LogDecay1436

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory

namespace Input2PoleCritical414.Consumer1436

theorem shell_input {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w g : ℝ → E} {d G : ℝ} (hd : 0 < d) (hG : 0 ≤ G)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w (((1 / 2 : ℝ) / s) • w s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2) :
    0 ≤ (Real.sqrt d)⁻¹ * ‖w d‖ ∧
    ∀ b ∈ Ioc 0 d, ‖w b‖ ≤ Real.sqrt b *
      ((Real.sqrt d)⁻¹ * ‖w d‖ + G * Real.sqrt (Real.log (d / b))) := by
  exact ⟨mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg d)) (norm_nonneg _),
    fun _ hb => log_decay hd hG hg hw he hb⟩

end Input2PoleCritical414.Consumer1436
