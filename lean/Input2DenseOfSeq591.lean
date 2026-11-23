import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open Filter Topology

namespace Input2DenseOfSeq591

theorem dense_of_seq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C) (C0 : Submodule ℂ H)
    (hseq : ∀ u : C, ∃ (w : ℕ → H) (hw : ∀ j, w j ∈ C0) (hwC : ∀ j, w j ∈ C),
      Tendsto (fun j => ‖w j - (u : H)‖) atTop (𝓝 0) ∧
      Tendsto (fun j => ‖(B ⟨w j, hwC j⟩ : H) - (B u : H)‖) atTop (𝓝 0)) :
    ∀ (u : C) (ε : ℝ), 0 < ε → ∃ (w : H) (hw : w ∈ C0) (hwC : w ∈ C),
      ‖w - (u : H)‖ < ε ∧ ‖(B ⟨w, hwC⟩ : H) - (B u : H)‖ < ε := by
  intro u ε hε
  obtain ⟨w, hw, hwC, h1, h2⟩ := hseq u
  have e1 := h1.eventually (gt_mem_nhds hε)
  have e2 := h2.eventually (gt_mem_nhds hε)
  obtain ⟨j, hj1, hj2⟩ := (e1.and e2).exists
  exact ⟨w j, hw j, hwC j, hj1, hj2⟩

end Input2DenseOfSeq591
