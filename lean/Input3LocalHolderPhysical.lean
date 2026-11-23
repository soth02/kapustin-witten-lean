import Input3LocalPhysicalMoment

open MeasureTheory
open Input3HolderSlice
noncomputable section
namespace Input3LocalFourierL2

/-- A uniform bound on the actual ordinary physical readouts, integrable in the source-height gap. -/
theorem holder_slice (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : Fin 5) (y s : ℝ), c ≤ y → y ≤ 4-c →
      c ≤ s → s ≤ 4-c → y ≠ s → ∀ k l : Fin 24,
      Integrable (fun r => (‖r‖+|y-s|)^(1/3:ℝ) * entryNorm i y s k l r) cube ∧
      (∫ r, (‖r‖+|y-s|)^(1/3:ℝ) * entryNorm i y s k l r ∂cube) ≤ B * |y-s|^(-(2/3):ℝ) := by
  obtain ⟨C,D,hC,hD,H⟩ := physical_slice_sq c hc hc2
  refine ⟨factor * (Real.sqrt C + Real.sqrt D), ?_, ?_⟩
  · unfold factor
    have hV := Input3HolderRadial.unitVolume_pos
    positivity
  · intro i y s hy hy4 hs hs4 hne k l
    obtain ⟨h1,h2,h3,h4⟩ := H i y s hy hy4 hs hs4 hne k l
    exact slice_squared (abs_pos.mpr (sub_ne_zero.mpr hne)) hC.le hD.le (fun r => norm_nonneg _) h1 h2 h3 h4

end Input3LocalFourierL2
