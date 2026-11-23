import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped ContDiff

namespace Input2HpairCutoff492

theorem cutoff_exists (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hξs : tsupport ξ ⊆ Set.Ioo 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2) ∧
      ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (2 * s / δ - 1)) ∧
      (∀ s : ℝ, s ≤ δ / 2 → Real.smoothTransition (2 * s / δ - 1) = 0) ∧
      (∀ s : ℝ, δ ≤ s → Real.smoothTransition (2 * s / δ - 1) = 1) := by
  have margin : ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2 := by
    rcases (tsupport ξ).eq_empty_or_nonempty with he | hn
    · exact ⟨1, by norm_num, by simp [he]⟩
    · obtain ⟨b, hb, hm⟩ := hξc.exists_isMinOn hn
        ((continuous_const.sub (continuous_id.pow 2)).continuousOn :
          ContinuousOn (fun b : ℝ => 1 - b ^ 2) (tsupport ξ))
      refine ⟨1 - b ^ 2, ?_, fun c hc => hm hc⟩
      have hb' := hξs hb
      have hp := mul_pos hb'.1 (sub_pos.mpr hb'.2)
      nlinarith
  obtain ⟨δ, hδ, hδξ⟩ := margin
  refine ⟨δ, hδ, hδξ, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    have hs' : 2 * s ≤ δ := by linarith
    have hd : 2 * s / δ ≤ 1 := (div_le_one hδ).2 hs'
    linarith
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    have hs' : 2 * δ ≤ 2 * s := by linarith
    have hd : 2 ≤ 2 * s / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith

end Input2HpairCutoff492
