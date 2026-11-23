import Input2MeridianAb443

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2MeridianMContinuous459

theorem meridian_M_continuous (B A' Ainv : ℝ → CValue →L[ℝ] CValue) (μ : ℂ)
    (hBc : ContinuousOn B (Set.Ioo (0 : ℝ) 1))
    (hA'c : ContinuousOn A' (Set.Ioo (0 : ℝ) 1))
    (hAinveq : ∀ b : ℝ, Ainv b = (Real.sqrt (1 - b ^ 2))⁻¹ •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2))) :
    ∃ M : ℝ → CValue →L[ℝ] CValue,
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue,
        M b z = μ • Ainv b z - B b (Ainv b z) + A' b (Ainv b z)) ∧
      ContinuousOn M (Set.Ioo (0 : ℝ) 1) := by
  have hic : ContinuousOn Ainv (Set.Ioo (0 : ℝ) 1) := by
    rw [show Ainv = fun b => (Real.sqrt (1 - b ^ 2))⁻¹ •
      ((Input2MovingGamma270.principalCLM 0).comp
        (Input2MovingGamma270.principalCLM 2)) from funext hAinveq]
    apply ContinuousOn.smul _ continuousOn_const
    apply ContinuousOn.inv₀
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
    intro b hb
    change Real.sqrt (1 - b ^ 2) ≠ 0
    have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    exact ne_of_gt (Real.sqrt_pos.2 hp)
  let S : CValue →L[ℝ] CValue := ContinuousLinearMap.lsmul ℝ ℂ μ
  refine ⟨fun b => S.comp (Ainv b) - (B b).comp (Ainv b) +
    (A' b).comp (Ainv b), ?_, ?_⟩
  · intro b hb z
    simp [S, ContinuousLinearMap.comp_apply]
  · exact ((continuousOn_const.clm_comp hic).sub (hBc.clm_comp hic)).add
      (hA'c.clm_comp hic)

end Input2MeridianMContinuous459
