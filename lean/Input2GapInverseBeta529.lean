import Input2GapSurjective518
import Input2GapInverse518
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped InnerProductSpace
open Filter Topology
namespace Input2GapInverseBeta529
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem range_isClosed_of_beta_gap (B : K →ₗ.[ℂ] K) (hc : B.IsClosed)
    (β : ℝ) (hβ : 0 < β)
    (hgap : ∀ v : B.domain, β * ‖(v : K)‖ ≤ ‖B v‖) :
    IsClosed (LinearMap.range B.toFun : Set K) := by
  classical
  apply isClosed_of_closure_subset
  intro w hw
  obtain ⟨z, hz, hzw⟩ := mem_closure_iff_seq_limit.mp hw
  choose v hv using hz
  have hvc : CauchySeq (fun n => (v n : K)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hzw.cauchySeq (β * ε) (mul_pos hβ hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hg := hgap (v m - v n)
    have hh := hN m hm n hn
    simp only [dist_eq_norm, ← hv m, ← hv n, ← map_sub, Submodule.coe_sub] at hh ⊢
    simp only [Submodule.coe_sub] at hg
    change β * ‖(v m : K) - (v n : K)‖ ≤ ‖B.toFun (v m - v n)‖ at hg
    nlinarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hvc
  have hp : (x, w) ∈ B.graph := hc.mem_of_tendsto (hx.prodMk_nhds hzw)
    (Eventually.of_forall fun n => by
      change ((v n : K), z n) ∈ B.graph
      rw [← hv n]
      exact B.mem_graph (v n))
  obtain ⟨u, _, hu⟩ := (LinearPMap.mem_graph_iff B).mp hp
  exact ⟨u, hu⟩

theorem range_orthogonal_eq_bot_beta (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B)
    (β : ℝ) (hβ : 0 < β)
    (hgap : ∀ v : B.domain, β * ‖(v : K)‖ ≤ ‖B v‖) :
    (LinearMap.range B.toFun)ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  have hz : ∀ v : B.domain, ⟪(0 : K), (v : K)⟫_ℂ = ⟪w, B v⟫_ℂ := by
    intro v
    simpa only [inner_zero_left] using
      ((LinearMap.range B.toFun).mem_orthogonal' w).mp hw (B v) ⟨v, rfl⟩ |>.symm
  have hm := LinearPMap.mem_adjoint_domain_of_exists w ⟨0, hz⟩
  have ha := LinearPMap.adjoint_apply_eq hB.dense_domain ⟨w, hm⟩ hz
  have key : ∀ f g : K →ₗ.[ℂ] K, f = g → ∀ x : f.domain,
      ∃ hx : (x : K) ∈ g.domain, g ⟨x, hx⟩ = f x := by
    rintro f g rfl x
    exact ⟨x.2, rfl⟩
  obtain ⟨hb, hval⟩ := key _ _ (LinearPMap.isSelfAdjoint_def.mp hB) ⟨w, hm⟩
  have hn := hgap ⟨w, hb⟩
  rw [hval, ha, norm_zero] at hn
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])

theorem surjective_of_beta_gap (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B)
    (β : ℝ) (hβ : 0 < β)
    (hgap : ∀ v : B.domain, β * ‖(v : K)‖ ≤ ‖B v‖) :
    ∀ w : K, ∃ v : B.domain, B v = w := by
  let R := LinearMap.range B.toFun
  have hc : IsClosed (R : Set K) := range_isClosed_of_beta_gap B
    (Input2GapSurjective518.isClosed_of_isSelfAdjoint B hB) β hβ hgap
  letI : CompleteSpace R := hc.completeSpace_coe
  have ht : R = ⊤ := Submodule.orthogonal_eq_bot_iff.mp (range_orthogonal_eq_bot_beta B hB β hβ hgap)
  intro w
  have hw : w ∈ R := by rw [ht]; trivial
  exact hw

theorem bounded_inverse_of_beta_gap (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B)
    (β : ℝ) (hβ : 0 < β)
    (hgap : ∀ v : B.domain, β * ‖(v : K)‖ ≤ ‖B v‖) :
    ∃ S : K →L[ℂ] K, ‖S‖ ≤ β⁻¹ ∧
      (∀ w : K, ∃ hw : S w ∈ B.domain, B ⟨S w, hw⟩ = w) ∧
      (∀ v : B.domain, S (B v) = (v : K)) ∧
      (∀ w₁ w₂ : K, ⟪S w₁, w₂⟫_ℂ = ⟪w₁, S w₂⟫_ℂ) := by
  classical
  have hsurj := surjective_of_beta_gap B hB β hβ hgap
  have hsym := Input2GapSurjective518.formal_self_adjoint_of_isSelfAdjoint B hB
  have hinj : Function.Injective B.toFun := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro v hv
      have hz : B v = 0 := hv
      have hn := hgap v
      rw [hz, norm_zero] at hn
      have : (v : K) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v : K)])
      simpa only [Submodule.mem_bot] using (Subtype.ext this : v = 0)
    · exact bot_le
  let e : B.domain ≃ₗ[ℂ] K := LinearEquiv.ofBijective B.toFun ⟨hinj, hsurj⟩
  have he (w : K) : B (e.symm w) = w := e.apply_symm_apply w
  let L : K →ₗ[ℂ] K := B.domain.subtype.comp e.symm.toLinearMap
  have hL (w : K) : ‖L w‖ ≤ β⁻¹ * ‖w‖ := by
    have hg := hgap (e.symm w)
    rw [he] at hg
    change ‖(e.symm w : K)‖ ≤ β⁻¹ * ‖w‖
    have hh : ‖(e.symm w : K)‖ ≤ ‖w‖ / β := (le_div_iff₀ hβ).2 (by nlinarith)
    simpa only [div_eq_mul_inv, mul_comm] using hh
  let S : K →L[ℂ] K := L.mkContinuous β⁻¹ hL
  refine ⟨S, LinearMap.mkContinuous_norm_le L (le_of_lt (inv_pos.mpr hβ)) hL, ?_, ?_, ?_⟩
  · intro w
    exact ⟨(e.symm w).property, he w⟩
  · intro v
    change (e.symm (e v) : K) = (v : K)
    rw [e.symm_apply_apply]
  · intro w₁ w₂
    have h := hsym (e.symm w₁) (e.symm w₂)
    rw [he, he] at h
    exact h.symm

theorem scaled_inverse_of_beta_gap (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B)
    (β : ℝ) (hβ : 0 < β)
    (hgap : ∀ v : B.domain, β * ‖(v : K)‖ ≤ ‖B v‖) :
    ∃ T : K →L[ℂ] K, ‖T‖ ≤ 1 ∧
      (∀ w : K, ∃ hw : T w ∈ B.domain, B ⟨T w, hw⟩ = (β : ℂ) • w) ∧
      (∀ v : B.domain, T (B v) = (β : ℂ) • (v : K)) ∧
      (∀ w₁ w₂ : K, ⟪T w₁, w₂⟫_ℂ = ⟪w₁, T w₂⟫_ℂ) := by
  obtain ⟨S, hn, hS, hSB, hsym⟩ := bounded_inverse_of_beta_gap B hB β hβ hgap
  let T : K →L[ℂ] K := (β : ℂ) • S
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · calc
      ‖T‖ = β * ‖S‖ := by simp [T, norm_smul, abs_of_pos hβ]
      _ ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left hn hβ.le
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hβ)
  · intro w
    obtain ⟨hw, hh⟩ := hS w
    change B.toFun ⟨S w, hw⟩ = w at hh
    refine ⟨B.domain.smul_mem (β : ℂ) hw, ?_⟩
    change B.toFun ((β : ℂ) • (⟨S w, hw⟩ : B.domain)) = (β : ℂ) • w
    rw [map_smul, hh]
  · intro v
    change (β : ℂ) • S (B v) = (β : ℂ) • (v : K)
    rw [hSB]
  · intro w₁ w₂
    change ⟪(β : ℂ) • S w₁, w₂⟫_ℂ = ⟪w₁, (β : ℂ) • S w₂⟫_ℂ
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hsym]
end Input2GapInverseBeta529
