import Input1QuotientIntegrability
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 Input1CapExtension Input1QuotientIntegrability
open scoped Topology ContDiff
namespace Input1QuotientMass

/-- The hypotheses are local estimates for the actual trace. They provide both
global integrability statements used by the cutoff identity. -/
theorem mass_hardy (g : Sphere → V) (hm : AEStronglyMeasurable (fun p => ‖g p‖^2) area)
    (hc : ContinuousOn g {p : Sphere | p.val ∈ domain})
    (hcoll : IntegrableOn (fun p => ‖g p‖^2 / (tau p)^2) {p : Sphere | tau p ≤ 1/2} area)
    (hbound : ∃ M : ℝ, ∀ᶠ p in 𝓝 Input1QuotientIntegrability.north, ‖g p‖ ≤ M) :
    Integrable (fun p => ‖g p‖^2) area ∧ Integrable (fun p => ‖(tau p)⁻¹ • g p‖^2) area := by
  obtain ⟨M, hM⟩ := hbound
  have hnorth : tau Input1QuotientIntegrability.north = 1 := by simp [tau,Input1QuotientIntegrability.north,sigma]
  have near : ∀ᶠ p in 𝓝 Input1QuotientIntegrability.north, 1/2 < tau p := continuous_tau.continuousAt
    (Ioi_mem_nhds (by rw [hnorth]; norm_num))
  have w := from_collar (fun p => ‖g p‖^2 / (tau p)^2)
    (hm.aemeasurable.div (continuous_tau.pow 2).aemeasurable).aestronglyMeasurable hcoll
    ((hc.norm.pow 2).div (continuous_tau.continuousOn.pow 2) (fun p hp => pow_ne_zero 2 (ne_of_gt hp.1))) (by
      refine ⟨4*M^2,?_⟩
      filter_upwards [near,hM] with p ht hM
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),div_le_iff₀ (sq_pos_of_pos (by linarith))]
      apply (pow_le_pow_left₀ (norm_nonneg _) hM 2).trans
      nlinarith [mul_nonneg (sq_nonneg M) (show 0 ≤ (tau p)^2-1/4 by
        nlinarith [mul_nonneg (show 0≤tau p-1/2 by linarith) (show 0≤tau p+1/2 by linarith)])])
  have hw : Integrable (fun p => ‖(tau p)⁻¹ • g p‖^2) area := by
    convert w using 1
    funext p
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,div_eq_mul_inv,mul_comm]
  exact ⟨mass_of_hardy g hm hw, hw⟩

end Input1QuotientMass
#print axioms Input1QuotientMass.mass_hardy
