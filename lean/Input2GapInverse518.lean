import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false
open scoped InnerProductSpace
namespace Input2GapInverse518

theorem bounded_inverse_of_gap_surj {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (B : K →ₗ.[ℂ] K)
    (hsym : ∀ x y : B.domain, ⟪B x, (y : K)⟫_ℂ = ⟪(x : K), B y⟫_ℂ)
    (hgap : ∀ v : B.domain, ‖(v : K)‖ ≤ ‖B v‖)
    (hsurj : ∀ w : K, ∃ v : B.domain, B v = w) :
    ∃ S : K →L[ℂ] K, ‖S‖ ≤ 1 ∧
      (∀ w : K, ∃ hw : S w ∈ B.domain, B ⟨S w, hw⟩ = w) ∧
      (∀ v : B.domain, S (B v) = (v : K)) ∧
      (∀ w₁ w₂ : K, ⟪S w₁, w₂⟫_ℂ = ⟪w₁, S w₂⟫_ℂ) := by
  classical
  have hinj : Function.Injective B.toFun := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro v hv
      have hz : B v = 0 := hv
      have hn := hgap v
      rw [hz, norm_zero] at hn
      have : (v : K) = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
      simpa only [Submodule.mem_bot] using (Subtype.ext this : v = 0)
    · exact bot_le
  let e : B.domain ≃ₗ[ℂ] K := LinearEquiv.ofBijective B.toFun ⟨hinj, hsurj⟩
  have he (w : K) : B (e.symm w) = w := e.apply_symm_apply w
  let L : K →ₗ[ℂ] K := B.domain.subtype.comp e.symm.toLinearMap
  have hL (w : K) : ‖L w‖ ≤ 1 * ‖w‖ := by
    simpa only [L, LinearMap.comp_apply, Submodule.subtype_apply, one_mul, he] using
      hgap (e.symm w)
  let S : K →L[ℂ] K := L.mkContinuous 1 hL
  have hSw (w : K) : S w = (e.symm w : K) := rfl
  refine ⟨S, LinearMap.mkContinuous_norm_le L (by norm_num) hL, ?_, ?_, ?_⟩
  · intro w
    refine ⟨(e.symm w).property, ?_⟩
    exact he w
  · intro v
    change (e.symm (e v) : K) = (v : K)
    rw [e.symm_apply_apply]
  · intro w₁ w₂
    have h := hsym (e.symm w₁) (e.symm w₂)
    rw [he, he] at h
    exact h.symm

theorem inverse_anticomm {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (B : K →ₗ.[ℂ] K) (S : K →L[ℂ] K)
    (hS : ∀ w : K, ∃ hw : S w ∈ B.domain, B ⟨S w, hw⟩ = w)
    (hSB : ∀ v : B.domain, S (B v) = (v : K))
    (Γ : K →L[ℂ] K) (hΓdom : ∀ v : B.domain, Γ (v : K) ∈ B.domain)
    (hanti : ∀ v : B.domain, B ⟨Γ (v : K), hΓdom v⟩ = -Γ (B v)) :
    ∀ w : K, Γ (S w) = -S (Γ w) := by
  intro w
  obtain ⟨hw, hBw⟩ := hS w
  have ha := hanti ⟨S w, hw⟩
  rw [hBw] at ha
  have hb := hSB ⟨Γ (S w), hΓdom ⟨S w, hw⟩⟩
  rw [ha, map_neg] at hb
  exact hb.symm

end Input2GapInverse518
