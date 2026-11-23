import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace Input2B4Nop534

theorem adjoint_of_relative {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : K →ₗ.[ℂ] K) (M : B.domain →ₗ[ℂ] K) (δ β : ℝ)
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hMb : ∀ v : B.domain, ‖M v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1)
    (hTdom : ∀ w : K, ∃ hw : T w ∈ B.domain, B ⟨T w, hw⟩ = (β : ℂ) • w) :
    ∃ N : K →L[ℂ] K, ‖N‖ ≤ δ * (β + 1) ∧
      ∀ (w : K) (hw : T w ∈ B.domain) (y : K), ⟪w, N y⟫_ℂ = ⟪M ⟨T w, hw⟩, y⟫_ℂ := by
  classical
  let L : K →ₗ[ℂ] B.domain := T.toLinearMap.codRestrict B.domain (fun w => (hTdom w).choose)
  let A : K →ₗ[ℂ] K := M.comp L
  have hA (w : K) : ‖A w‖ ≤ (δ * (β + 1)) * ‖w‖ := by
    have hB : B (L w) = (β : ℂ) • w := (hTdom w).choose_spec
    have hTw : ‖T w‖ ≤ ‖w‖ := calc
      ‖T w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg w)
      _ = ‖w‖ := one_mul _
    calc
      ‖A w‖ ≤ δ * (‖B (L w)‖ + ‖((L w) : K)‖) := hMb (L w)
      _ = δ * (β * ‖w‖ + ‖T w‖) := by rw [hB, norm_smul]; simp [L, abs_of_nonneg hβ]
      _ ≤ δ * (β * ‖w‖ + ‖w‖) := mul_le_mul_of_nonneg_left (add_le_add_left hTw _) hδ
      _ = (δ * (β + 1)) * ‖w‖ := by ring
  let C : K →L[ℂ] K := A.mkContinuous (δ * (β + 1)) hA
  refine ⟨ContinuousLinearMap.adjoint C, ?_, ?_⟩
  · rw [ContinuousLinearMap.adjoint.norm_map]
    exact A.mkContinuous_norm_le (mul_nonneg hδ (by linarith)) hA
  · intro w hw y
    exact ContinuousLinearMap.adjoint_inner_right C w y

end Input2B4Nop534
