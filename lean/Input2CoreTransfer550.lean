import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Input2CoreTransfer550

/-- Generic core transfer (planner unit input2/550/CORE-TRANSFER-GENERIC-LEAN).
A lower bound `β ‖u‖ ≤ ‖B u‖` on a subcore `C0 ≤ C` passes to every `u : C` that is an
ε-graph limit of `C0` (both `‖w - u‖ < ε` and `‖B w - B u‖ < ε`).
Proof: for `ε > 0` put `δ := ε / (1 + |β|)` and take `w ∈ C0` from `hdense u δ`. Then
`β (‖u‖ - ‖w‖) ≤ |β| ‖w - u‖ ≤ |β| δ`, `β ‖w‖ ≤ ‖B w‖ ≤ ‖B u‖ + ‖B w - B u‖ ≤ ‖B u‖ + δ`,
so `β ‖u‖ ≤ ‖B u‖ + (1 + |β|) δ = ‖B u‖ + ε`; conclude with `le_of_forall_pos_le_add`. -/
theorem core_transfer {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C) (C0 : Submodule ℂ H) (hC0 : C0 ≤ C) (β : ℝ)
    (hgap0 : ∀ (u : H) (hu : u ∈ C0), β * ‖u‖ ≤ ‖(B ⟨u, hC0 hu⟩ : H)‖)
    (hdense : ∀ (u : C) (ε : ℝ), 0 < ε → ∃ (w : H) (hw : w ∈ C0),
      ‖w - (u : H)‖ < ε ∧ ‖(B ⟨w, hC0 hw⟩ : H) - (B u : H)‖ < ε) :
    ∀ u : C, β * ‖(u : H)‖ ≤ ‖(B u : H)‖ := by
  intro u
  have hA : 0 < 1 + |β| := by positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ : ℝ := ε / (1 + |β|) with hδdef
  have hδ : 0 < δ := div_pos hε hA
  have hδε : (1 + |β|) * δ = ε := by
    rw [hδdef]; field_simp
  obtain ⟨w, hw, h1, h2⟩ := hdense u δ hδ
  -- the lower bound on the subcore
  have hg : β * ‖w‖ ≤ ‖(B ⟨w, hC0 hw⟩ : H)‖ := hgap0 w hw
  -- `‖B w‖ ≤ ‖B u‖ + ‖B w - B u‖`
  have h3 : ‖(B ⟨w, hC0 hw⟩ : H)‖ - ‖(B u : H)‖ ≤ ‖(B ⟨w, hC0 hw⟩ : H) - (B u : H)‖ :=
    norm_sub_norm_le _ _
  -- `β (‖u‖ - ‖w‖) ≤ |β| ‖w - u‖`
  have h4 : β * (‖(u : H)‖ - ‖w‖) ≤ |β| * ‖w - (u : H)‖ := by
    calc β * (‖(u : H)‖ - ‖w‖) ≤ |β * (‖(u : H)‖ - ‖w‖)| := le_abs_self _
      _ = |β| * |‖(u : H)‖ - ‖w‖| := abs_mul _ _
      _ ≤ |β| * ‖(u : H) - w‖ :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg β)
      _ = |β| * ‖w - (u : H)‖ := by rw [norm_sub_rev]
  have h5 : |β| * ‖w - (u : H)‖ ≤ |β| * δ :=
    mul_le_mul_of_nonneg_left h1.le (abs_nonneg β)
  have h6 : β * ‖(u : H)‖ = β * ‖w‖ + β * (‖(u : H)‖ - ‖w‖) := by ring
  have h7 : (1 + |β|) * δ = δ + |β| * δ := by ring
  linarith

end Input2CoreTransfer550
